import Erdos1052Z11BinaryFactor566
import Erdos1052Z11BinarySmallIndexCases
import Erdos1052Z11Core45BinaryValuationLower

namespace OMA.Erdos1052Z11Core45BinaryIndicesBelow593

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryIndexSuccessor (core45_binary_not_dvd_of_small_successor)
open OMA.Erdos1052Z11BinaryFactor566
  (binaryFactor566 binary_factor_566_prime binary_factor_566_dvd binary_factor_566_successor)
open OMA.Erdos1052Z11BinarySmallIndexCases (core45_binary_not_dvd_of_small_index)
open OMA.Erdos1052Z11Core45BinaryValuationLower (fourteen_exterior_and_binary_ge_566)

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024

/-- The seed factor at index 283 would force the unavailable prime 449. -/
theorem core45_binary_not_dvd_283 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    ¬ 283 ∣ padicValNat 2 n := by
  have h449 : ∀ b ∈ partners, 449 ∉ coreWith2179742219647188991 b := by
    decide +kernel
  exact core45_binary_not_dvd_of_small_successor h hS hm4 he4 hb hCore
    (by decide : Odd 283) binary_factor_566_prime
    (by decide +kernel : binaryFactor566 ≠ 2) (by decide +kernel : binaryFactor566 ≠ 11)
    binary_factor_566_dvd (by decide : Nat.Prime 449) (by decide) (by decide)
    binary_factor_566_successor (by decide) (h449 b hb)

/-- No odd index in the interval from 283 to 591 divides the binary exponent. -/
theorem core45_binary_excludes_index_interval {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 283 ≤ j) (hjHi : j < 593) :
    ¬ j ∣ padicValNat 2 n := by
  by_cases hj283 : j = 283
  · subst j
    exact core45_binary_not_dvd_283 h hS hm4 he4 hb hCore
  · have hjMod := Nat.odd_iff.mp hj
    exact core45_binary_not_dvd_of_small_index h hS hm4 he4 hb hCore hj (by omega) hjHi

/-- Both original cores require fourteen exterior primes and binary exponent at least 1186. -/
theorem fourteen_exterior_and_binary_ge_1186 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 1186 ≤ padicValNat 2 n := by
  obtain ⟨hCount,hmLo⟩ := fourteen_exterior_and_binary_ge_566 h hS hm4 he4 hb hCore
  refine ⟨hCount,le_of_not_gt fun hmHi => ?_⟩
  let j := padicValNat 2 n / 2
  have hjOdd : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hjLo : 283 ≤ j := by dsimp [j]; omega
  have hjHi : j < 593 := by dsimp [j]; omega
  have hjDvd : j ∣ padicValNat 2 n := ⟨2, by dsimp [j]; omega⟩
  exact core45_binary_excludes_index_interval h hS hm4 he4 hb hCore hjOdd hjLo hjHi hjDvd

end OMA.Erdos1052Z11Core45BinaryIndicesBelow593
