import Erdos1052Z11NearNormalizedSophieBlocks
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieLowElevenFactor

open scoped BigOperators
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private sophie_product from Erdos1052Z11FourSophieBinaryBlocks
open private sophie_shift_le from Erdos1052Z11NestedSophieDivisibility

set_option Elab.async false
set_option maxHeartbeats 9000000

/-- A divisor of a product of distinct primes is the product of its prime divisors. -/
theorem divisor_prime_factors_of_prime_product {B : Finset ℕ} {d : ℕ}
    (hPrimes : ∀ p ∈ B, p.Prime) (hDvd : d ∣ ∏ p ∈ B, p) :
    d.primeFactors ⊆ B ∧ (∏ p ∈ d.primeFactors, p) = d := by
  have hSquarefree : Squarefree (∏ p ∈ B, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hPrimes p hp).prime.squarefree
    intro p hp q hq hNe
    apply Nat.coprime_iff_isRelPrime.mp
    exact (hPrimes p hp).coprime_iff_not_dvd.mpr fun hDiv =>
      hNe ((Nat.prime_dvd_prime_iff_eq (hPrimes p hp) (hPrimes q hq)).mp hDiv)
  have hSubset := Nat.primeFactors_mono hDvd hSquarefree.ne_zero
  rw [Nat.primeFactors_prod hPrimes] at hSubset
  exact ⟨hSubset, Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hDvd hSquarefree)⟩

/-- The raw Sophie block is its normalized block times the factor removed by normalization. -/
theorem raw_sophie_block_scale {u : ℕ} (hOdd : Odd u) (sign : Bool) :
    ∃ c : ℕ, (c = 1 ∨ c = 5) ∧
      (if sign then sophiePlus u else sophieMinus u) =
        c * (if sign then plusBlock u else minusBlock u) := by
  by_cases hFive : (5 : ℕ) ∣ sophiePlus u
  · cases sign
    · refine ⟨1, Or.inl rfl, ?_⟩
      change sophieMinus u = 1 * minusBlock u
      rw [minusBlock, if_pos hFive, one_mul]
    · refine ⟨5, Or.inr rfl, ?_⟩
      change sophiePlus u = 5 * plusBlock u
      rw [plusBlock, if_pos hFive, Nat.mul_div_cancel' hFive]
  · cases sign
    · have hMod := Nat.odd_iff.mp hOdd
      have hFiveRaw := five_dvd_binary_seed (m := 2 * u) (by omega)
      rw [sophie_product hOdd] at hFiveRaw
      have hMinusFive : (5 : ℕ) ∣ sophieMinus u :=
        ((by decide : Nat.Prime 5).dvd_mul.mp hFiveRaw).resolve_right hFive
      refine ⟨5, Or.inr rfl, ?_⟩
      change sophieMinus u = 5 * minusBlock u
      rw [minusBlock, if_neg hFive, Nat.mul_div_cancel' hMinusFive]
    · refine ⟨1, Or.inl rfl, ?_⟩
      change sophiePlus u = 1 * plusBlock u
      rw [plusBlock, if_neg hFive, one_mul]

/-- Express twice a raw Sophie block by its signed squared residue modulo a positive modulus. -/
theorem twice_raw_sophie_block_modEq {u M : ℕ} (hOdd : Odd u) (hM : 0 < M) (sign : Bool) :
    (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1)
      ≡ 2 * (if sign then sophiePlus u else sophieMinus u) [MOD M] := by
  let x : ℕ := 2 ^ ((u + 1) / 2)
  have hMod := Nat.odd_iff.mp hOdd
  have hTwice : (u + 1) / 2 * 2 = u + 1 := by omega
  have hSquare : x ^ 2 = (2 : ℕ) ^ u * 2 := by
    dsimp only [x]
    rw [← pow_mul, hTwice, pow_succ]
  cases sign
  · change (x % M + (M - 1)) ^ 2 + 1 ≡ 2 * sophieMinus u [MOD M]
    let y := x - 1
    have hy : y + 1 = x := Nat.sub_add_cancel (Nat.one_le_pow _ _ Nat.zero_lt_two)
    have hMinusSum : sophieMinus u + x = (2 : ℕ) ^ u + 1 := by
      exact Nat.sub_add_cancel (sophie_shift_le u)
    have hExpanded : y ^ 2 + 1 + 2 * x = 2 * sophieMinus u + 2 * x := calc
      _ = (y + 1) ^ 2 + 2 := by rw [← hy]; ring
      _ = 2 * (2 ^ u + 1) := by rw [hy, hSquare]; ring
      _ = 2 * (sophieMinus u + x) := by rw [hMinusSum]
      _ = _ := by ring
    have hShift : x % M + (M - 1) ≡ y [MOD M] := calc
      _ ≡ x + (M - 1) [MOD M] := (Nat.mod_modEq x M).add_right (M - 1)
      _ = y + M := by omega
      _ ≡ y [MOD M] := by
        have hMZero : M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
        simpa only [Nat.add_zero] using hMZero.add_left y
    have hCong := (hShift.pow 2).add_right 1
    rwa [Nat.add_right_cancel hExpanded] at hCong
  · change (x % M + 1) ^ 2 + 1 ≡ 2 * sophiePlus u [MOD M]
    have hPlus : (x + 1) ^ 2 + 1 = 2 * sophiePlus u := calc
      _ = x ^ 2 + 2 * x + 2 := by ring
      _ = 2 * sophiePlus u := by
        rw [hSquare]
        change 2 ^ u * 2 + 2 * x + 2 = 2 * (2 ^ u + 1 + x)
        ring
    have hCong := (((Nat.mod_modEq x M).add_right 1).pow 2).add_right 1
    rwa [hPlus] at hCong

private theorem prod_modEq_unit {P : Finset ℕ} (h : ∀ p ∈ P, p ≡ 14640 [MOD 14641]) :
    (∏ p ∈ P, p) ≡ 1 [MOD 14641] ∨ (∏ p ∈ P, p) ≡ 14640 [MOD 14641] := by
  classical
  induction P using Finset.induction_on with
  | empty => exact Or.inl (by rw [Finset.prod_empty])
  | insert p P hp ih =>
    rw [Finset.prod_insert hp]
    have hHead := h p (Finset.mem_insert_self _ _)
    rcases ih (fun q hq => h q (Finset.mem_insert_of_mem hq)) with hTail | hTail
    · exact Or.inr (by simpa only [mul_one] using hHead.mul hTail)
    · exact Or.inl ((hHead.mul hTail).trans (by decide))

private theorem allowed_residue_of_scaled_unit {r c d : ℕ} (hScale : c = 1 ∨ c = 5)
    (hUnit : d ≡ 1 [MOD 14641] ∨ d ≡ 14640 [MOD 14641])
    (hRaw : r ≡ 2 * c * d [MOD 14641]) :
    r % 14641 ∈ ([2,10,14639,14631] : List ℕ) := by
  rcases hScale with rfl | rfl <;> rcases hUnit with hD | hD
  all_goals
    have hEq := hRaw.trans (hD.mul_left _)
    unfold Nat.ModEq at hEq
    rw [hEq]
    decide

/-- The excluded signed residues force at least one block factor of low eleven-adic weight. -/
theorem low_eleven_prime_factor_of_sophie_residue {u : ℕ} {B : Finset ℕ}
    (hOdd : Odd u) (hLo : 2503 ≤ u) (hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5)
    (hPrimes : ∀ p ∈ B, p.Prime) (sign : Bool)
    (hRes : (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641
      ∉ ([2,10,14639,14631] : List ℕ)) :
    ∃ p ∈ B, p ∣ (if sign then plusBlock u else minusBlock u) ∧ padicValNat 11 (p + 1) ≤ 3 := by
  let d := if sign then plusBlock u else minusBlock u
  have hBlocks := (normalized_sophie_blocks_large_product hOdd hLo).1
  have hDvd : d ∣ ∏ p ∈ B, p := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  obtain ⟨hFactors,hFactorProduct⟩ := divisor_prime_factors_of_prime_product hPrimes hDvd
  by_contra hNone
  have hEvery : ∀ p ∈ d.primeFactors, p ≡ 14640 [MOD 14641] := by
    intro p hp
    have hpDvd := Nat.dvd_of_mem_primeFactors hp
    have hpWeight : 4 ≤ padicValNat 11 (p + 1) := by
      by_contra hSmall
      exact hNone ⟨p, hFactors hp, hpDvd, by omega⟩
    have hPower : 14641 ∣ p + 1 :=
      (Nat.pow_dvd_iff_le_padicValNat (p := 11) (k := 4) (by decide) (Nat.succ_ne_zero p)).mpr hpWeight
    exact Nat.ModEq.add_right_cancel' 1
      ((Nat.modEq_zero_iff_dvd.mpr hPower).trans (by decide : (0 : ℕ) ≡ 14640 + 1 [MOD 14641]))
  have hUnit := prod_modEq_unit hEvery
  rw [hFactorProduct] at hUnit
  obtain ⟨c, hScale, hNorm⟩ := raw_sophie_block_scale hOdd sign
  have hRaw := twice_raw_sophie_block_modEq (M := 14641) hOdd (by decide) sign
  change (if sign then sophiePlus u else sophieMinus u) = c * d at hNorm
  rw [hNorm, ← mul_assoc] at hRaw
  exact hRes (allowed_residue_of_scaled_unit hScale hUnit hRaw)

#print axioms divisor_prime_factors_of_prime_product
#print axioms raw_sophie_block_scale
#print axioms twice_raw_sophie_block_modEq
#print axioms low_eleven_prime_factor_of_sophie_residue

end OMA.Erdos1052Z11NineSophieLowElevenFactor
