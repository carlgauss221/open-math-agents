import Erdos1052Z11OddSupportAndSecondExterior
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11FourSophieBinaryBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryHalfModEight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private sophie_product from Erdos1052Z11FourSophieBinaryBlocks

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem two_cast_pow_period (k : ℕ) :
    (2 : ZMod 15) ^ k = 2 ^ (k % 4) := by
  have hPeriod : (2 : ZMod 15) ^ 4 = 1 := by decide +kernel
  conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, hPeriod, one_pow, mul_one]

private theorem bad_residue_of_cast {d c : ℕ} (h : (d : ZMod 15) = (c : ZMod 15))
    (hc3 : c % 3 = 2) (hc5 : c % 5 ≠ 0) : d % 3 = 2 ∧ ¬ 5 ∣ d := by
  have hMod := (ZMod.natCast_eq_natCast_iff d c 15).mp h
  have h3 : d % 3 = c % 3 := hMod.of_dvd (by decide)
  have h5 : d % 5 = c % 5 := hMod.of_dvd (by decide)
  exact ⟨h3.trans hc3, fun hDvd => hc5 (h5.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hDvd))⟩

private theorem bad_sophie_factor {s : ℕ} (hBad : s % 8 = 5 ∨ s % 8 = 7) :
    ∃ d : ℕ, d ∣ (2 ^ (2 * s) + 1) ∧ d % 3 = 2 ∧ ¬ 5 ∣ d := by
  let a := (2 : ℕ) ^ s
  let b := (2 : ℕ) ^ ((s + 1) / 2)
  have hbLe : b ≤ a + 1 := (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans
    (Nat.le_add_right _ _)
  have hOdd : Odd s := Nat.odd_iff.mpr (by rcases hBad with h | h <;> omega)
  have hFactor : (2 : ℕ) ^ (2 * s) + 1 = (a + 1 - b) * (a + 1 + b) :=
    sophie_product hOdd
  have ha : (a : ZMod 15) = (2 : ZMod 15) ^ (s % 4) := by
    simpa only [a, Nat.cast_pow, Nat.cast_ofNat] using two_cast_pow_period s
  have hb : (b : ZMod 15) = (2 : ZMod 15) ^ (((s + 1) / 2) % 4) := by
    simpa only [b, Nat.cast_pow, Nat.cast_ofNat] using two_cast_pow_period ((s + 1) / 2)
  rcases hBad with hFive | hSeven
  · let d := a + 1 + b
    have hA : s % 4 = 1 := by omega
    have hB : (s + 1) / 2 % 4 = 3 := by omega
    have hCast : (d : ZMod 15) = ((11 : ℕ) : ZMod 15) := by
      simp only [d, Nat.cast_add, Nat.cast_one, ha, hb, hA, hB]
      decide +kernel
    exact ⟨d, hFactor.symm ▸ dvd_mul_left d (a + 1 - b),
      bad_residue_of_cast hCast (by decide) (by decide)⟩
  · let d := a + 1 - b
    have hA : s % 4 = 3 := by omega
    have hB : (s + 1) / 2 % 4 = 0 := by omega
    have hCast : (d : ZMod 15) = ((8 : ℕ) : ZMod 15) := by
      simp only [d, Nat.cast_sub hbLe, Nat.cast_add, Nat.cast_one, ha, hb, hA, hB]
      decide +kernel
    exact ⟨d, hFactor.symm ▸ dvd_mul_right d (a + 1 + b),
      bad_residue_of_cast hCast (by decide) (by decide)⟩

private theorem divisor_mod_three {T : Finset ℕ} {d : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hMod : ∀ p ∈ T, p % 3 = 1)
    (hDvd : d ∣ ∏ p ∈ T, p) : d % 3 = 1 := by
  rw [← prime_divisor_filter_product_eq hPrime hDvd]
  exact Finset.prod_induction id (fun z : ℕ => z % 3 = 1)
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) (by decide)
    (fun p hp => hMod p (Finset.mem_of_mem_filter _ hp))

/-- Every exterior prime is one modulo three because five is the unique supplier of three. -/
theorem core45_exterior_mod_three {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    ∀ p ∈ P \ C, p % 3 = 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hSourceThree⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have hCsmall : 3 ∈ C ∧ 5 ∈ C := (by
    decide +kernel : ∀ c ∈ partners, 3 ∈ coreWith2179742219647188991 c ∧
      5 ∈ coreWith2179742219647188991 c) b hb
  change ∀ p ∈ P \ C, p % 3 = 1
  intro p hp
  obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
  have hNotZero : p % 3 ≠ 0 := by
    intro hz
    have hThree := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hpP).1).mp
      (Nat.dvd_of_mod_eq_zero hz)
    exact hpC (hThree ▸ hCsmall.1)
  have hNotTwo : p % 3 ≠ 2 := by
    intro ht
    have hdSucc : 3 ∣ p + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, ht]
    exact hpC ((hSourceThree p hpP hdSucc).symm ▸ hCsmall.2)
  omega

/-- The binary half-exponent in either 45-prime core is 1 or 3 modulo 8. -/
theorem core45_binary_half_mod_eight_one_or_three {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let s := padicValNat 2 n / 2
    s % 8 = 1 ∨ s % 8 = 3 := by
  let m := padicValNat 2 n
  let s := m / 2
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  have hsDouble : 2 * s = m := by dsimp only [s, m]; omega
  have hsOdd : s % 2 = 1 := by dsimp only [s, m]; omega
  change s % 8 = 1 ∨ s % 8 = 3
  by_contra! hCase
  have hBad : s % 8 = 5 ∨ s % 8 = 7 := by omega
  obtain ⟨d, hdRaw, hdMod, hdNoFive⟩ := bad_sophie_factor hBad
  rw [hsDouble] at hdRaw
  have hNormalize : 5 * X = 2 ^ m + 1 := Nat.mul_div_cancel' (five_dvd_binary_seed hm4)
  have hCoprime : d.Coprime 5 :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hdNoFive).symm
  have hdX : d ∣ X := hCoprime.dvd_of_dvd_mul_left (hNormalize.symm ▸ hdRaw)
  have hX : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hMod : ∀ p ∈ T, p % 3 = 1 := core45_exterior_mod_three h hS hm4 hb hCore
  have hdOne := divisor_mod_three hPrime hMod (hdX.trans hX)
  omega

#print axioms core45_exterior_mod_three
#print axioms core45_binary_half_mod_eight_one_or_three

end OMA.Erdos1052Z11BinaryHalfModEight
