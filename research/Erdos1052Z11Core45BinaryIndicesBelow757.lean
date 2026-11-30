import Erdos1052Z11BinaryFactor1306
import Erdos1052Z11BinaryIndexSecondSuccessor
import Erdos1052Z11Core45BinaryIndicesBelow653
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45BinaryIndicesBelow757

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryFactor1306
  (binaryFactor1306 binary_factor_1306_prime binary_factor_1306_dvd binary_factor_1306_successor)
open OMA.Erdos1052Z11BinaryIndexSecondSuccessor (binary_not_dvd_of_squared_second_successor)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (small_binary_divisor_has_core_factor)
open OMA.Erdos1052Z11Core45BinaryIndicesBelow653
  (fourteen_exterior_and_binary_ge_1306)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2048

/-- A binary seed prime at index 653 would supply 233, whose successor repeats 3. -/
theorem binary_not_dvd_653 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) :
    ¬ 653 ∣ padicValNat 2 n :=
  binary_not_dvd_of_squared_second_successor h hS hm4
    (by decide : Odd 653) binary_factor_1306_prime
    (by decide +kernel : binaryFactor1306 ≠ 2) (by decide +kernel : binaryFactor1306 ≠ 11)
    binary_factor_1306_dvd (by decide : Nat.Prime 233) (by decide) (by decide)
    binary_factor_1306_successor (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)

-- Witnesses at odd half-indices 655 to 755, taken from the accepted
-- binary divisor sieves and checked against both 45-prime cores.
private def smallWitnesses : Array ℕ :=
  #[
  41, 13, 5273, 93405283373, 13, 29, 277, 13, 397, 2693,
  13, 5417, 29, 13, 1951402384429, 41, 13, 53, 11057, 13,
  41, 137, 13, 4846812462461, 149, 13, 29, 2837, 13, 277,
  41, 13, 8629, 29, 13, 41, 2909, 13, 137, 627449,
  13, 269, 2957, 13, 260683037, 41, 13, 29, 9013, 13,
  41
  ]

private def smallWitness (i : ℕ) : ℕ := smallWitnesses[i]?.getD 1

private theorem checked_small_witnesses :
    ∀ i ∈ Finset.range 51, let d := smallWitness i
      1 < d ∧ d < 25364273089539473407 ∧ d ∣ 2 ^ (2 * (655 + 2 * i)) + 1 ∧
      ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d := by
  decide +kernel

private theorem core45_binary_not_dvd_of_small_index {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 655 ≤ j) (hjHi : j < 757) :
    ¬ j ∣ padicValNat 2 n := by
  intro hjDvd
  have hjMod := Nat.odd_iff.mp hj
  let i := (j - 655) / 2
  have hi : i ∈ Finset.range 51 := Finset.mem_range.mpr (by dsimp [i]; omega)
  have hjEq : 655 + 2 * i = j := by dsimp [i]; omega
  obtain ⟨hd,hdSmall,hdPow,hdNo⟩ := checked_small_witnesses i hi
  rw [hjEq] at hdPow
  have hdSeed := hdPow.trans (binary_seed_dvd_of_odd_index hm4 hj hjDvd)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p,hpCore,_,hpDvd⟩ :=
    small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hdSeed
  exact hdNo b hb p hpCore hpDvd

/-- No odd index from 283 to 755 divides the binary exponent in either core. -/
theorem core45_binary_excludes_index_interval {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 283 ≤ j) (hjHi : j < 757) :
    ¬ j ∣ padicValNat 2 n := by
  by_cases hOld : j < 653
  · exact OMA.Erdos1052Z11Core45BinaryIndicesBelow653.core45_binary_excludes_index_interval
      h hS hm4 he4 hb hCore hj hjLo hOld
  by_cases h653 : j = 653
  · subst j
    exact binary_not_dvd_653 h hS hm4
  have hjMod := Nat.odd_iff.mp hj
  exact core45_binary_not_dvd_of_small_index h hS hm4 he4 hb hCore hj (by omega) hjHi

/-- Both original cores require fourteen exteriors and binary exponent at least 1514. -/
theorem fourteen_exterior_and_binary_ge_1514 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 1514 ≤ padicValNat 2 n := by
  obtain ⟨hCount,hmLo⟩ := fourteen_exterior_and_binary_ge_1306 h hS hm4 he4 hb hCore
  refine ⟨hCount,le_of_not_gt fun hmHi => ?_⟩
  let j := padicValNat 2 n / 2
  have hjOdd : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hjLo : 283 ≤ j := by dsimp [j]; omega
  have hjHi : j < 757 := by dsimp [j]; omega
  have hjDvd : j ∣ padicValNat 2 n := ⟨2, by dsimp [j]; omega⟩
  exact core45_binary_excludes_index_interval h hS hm4 he4 hb hCore hjOdd hjLo hjHi hjDvd

end OMA.Erdos1052Z11Core45BinaryIndicesBelow757
