import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000

/-- At an odd prime half-index other than three, every divisor of the normalized
eleven seed is one modulo twelve times the half-index. -/
theorem core45_eleven_seed_divisor_mod_of_prime_half {n b s d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2 * s) (hs : s.Prime) (hsOdd : Odd s) (hs3 : s ≠ 3)
    (hd : d ∣ (1 + 11 ^ (2 * s)) / 122) :
    d % (12 * s) = 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (hP p (Finset.mem_sdiff.mp hp).1).1
  have hSeedDvd : (1 + 11 ^ (2 * s)) / 122 ∣ ∏ p ∈ T, p := by
    have hBoth := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
    simp only [he] at hBoth
    exact (dvd_mul_left _ _).trans hBoth
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ (2 * s) := by
    have hExp : (2 * s) % 4 = 2 := by simpa only [he] using he4
    rw [Nat.add_comm]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index hExp (by decide : Odd 1) (one_dvd _))
  have hCoprime : Nat.Coprime 3 (4 * s) := by
    have hNoThree : ¬ 3 ∣ s := fun hsDvd =>
      hs3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp hsDvd).symm
    exact (by decide : Nat.Coprime 3 4).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr hNoThree)
  have hModulus : 1 < 12 * s := by have := hs.two_le; omega
  rw [← prime_divisor_filter_product_eq hPrime (hd.trans hSeedDvd)]
  refine Finset.prod_induction id (fun z : ℕ => z % (12 * s) = 1)
    (fun a b ha hb => by rw [Nat.mul_mod, ha, hb, one_mul, Nat.mod_eq_of_lt hModulus])
    (Nat.mod_eq_of_lt hModulus) ?_
  intro p hp
  obtain ⟨hpT, hpDvd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hpT
  have hpLo := (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP p hpP hpC).1
  have hpMod3 := core45_exterior_mod_three h hS hm4 hb hCore p hpT
  have hpSub3 : 3 ∣ p - 1 := by omega
  have hpRaw : p ∣ 1 + 11 ^ (2 * s) :=
    hpDvd.trans (hd.trans (Nat.div_dvd_of_dvd h122))
  have hpOrder : 4 * s ∣ p - 1 :=
    four_mul_index_dvd_prime_sub_one_of_eleven_seed (hPrime p hpT) (by omega) hs hsOdd hpRaw
  have hpSub : 12 * s ∣ p - 1 := by
    simpa only [← Nat.mul_assoc] using hCoprime.mul_dvd_of_dvd_of_dvd hpSub3 hpOrder
  have hSubMod := Nat.dvd_iff_mod_eq_zero.mp hpSub
  calc
    p % (12 * s) = (p - 1 + 1) % (12 * s) := congrArg (· % (12 * s)) (by omega)
    _ = 1 := by rw [Nat.add_mod, hSubMod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hModulus]

/-- For the eleven exponent 2446, every divisor of its normalized seed
has residue one modulo 14676. -/
theorem core45_eleven_seed_divisor_mod_14676_at_2446 {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446) (hd : d ∣ (1 + 11 ^ (2446 : ℕ)) / 122) :
    d % 14676 = 1 :=
  core45_eleven_seed_divisor_mod_of_prime_half (s := 1223)
    h hS hm4 he4 hb hCore he (by norm_num) (by decide) (by decide) hd

#print axioms core45_eleven_seed_divisor_mod_of_prime_half
#print axioms core45_eleven_seed_divisor_mod_14676_at_2446

end OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446
