import Erdos1052Z11BinaryFactor1186
import Erdos1052Z11BinaryIndexSquare
import Erdos1052Z11Core45BinaryIndicesBelow593
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45BinaryIndicesBelow653

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryFactor1186
  (binaryFactor1186 binary_factor_1186_prime binary_factor_1186_dvd binary_factor_1186_successor)
open OMA.Erdos1052Z11BinaryIndexSquare (binary_not_dvd_of_squared_successor)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (small_binary_divisor_has_core_factor)
open OMA.Erdos1052Z11Core45BinaryIndicesBelow593
  (core45_binary_excludes_index_interval fourteen_exterior_and_binary_ge_1186)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2048

/-- The factor of the binary term at index 593 has a forbidden square in its successor. -/
theorem binary_not_dvd_593 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) :
    ¬ 593 ∣ padicValNat 2 n :=
  binary_not_dvd_of_squared_successor h hS hm4
    (by decide : Odd 593) binary_factor_1186_prime
    (by decide +kernel : binaryFactor1186 ≠ 2) (by decide +kernel : binaryFactor1186 ≠ 11)
    binary_factor_1186_dvd (by decide : Nat.Prime 3) (by decide) (by decide)
    binary_factor_1186_successor

-- Witnesses at odd half-indices 595 to 651, taken from the accepted
-- binary divisor sieves and checked against both 45-prime cores.
private def smallWitnesses : Array ℕ :=
  #[
  29, 13, 4793, 685141, 13, 41, 7889023609, 13, 53, 17458241,
  13, 86381, 2477, 13, 29, 41, 13, 137, 328121, 13,
  41, 29, 13, 62248793, 7981661881, 13, 854041, 397, 13
  ]

private def smallWitness (i : ℕ) : ℕ := smallWitnesses[i]?.getD 1

private theorem checked_small_witnesses :
    ∀ i ∈ Finset.range 29, let d := smallWitness i
      1 < d ∧ d < 25364273089539473407 ∧ d ∣ 2 ^ (2 * (595 + 2 * i)) + 1 ∧
      ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d := by
  decide +kernel

private theorem core45_binary_not_dvd_of_small_index {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 595 ≤ j) (hjHi : j < 653) :
    ¬ j ∣ padicValNat 2 n := by
  intro hjDvd
  have hjMod := Nat.odd_iff.mp hj
  let i := (j - 595) / 2
  have hi : i ∈ Finset.range 29 := Finset.mem_range.mpr (by dsimp [i]; omega)
  have hjEq : 595 + 2 * i = j := by dsimp [i]; omega
  obtain ⟨hd,hdSmall,hdPow,hdNo⟩ := checked_small_witnesses i hi
  rw [hjEq] at hdPow
  have hdSeed := hdPow.trans (binary_seed_dvd_of_odd_index hm4 hj hjDvd)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p,hpCore,_,hpDvd⟩ :=
    small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hdSeed
  exact hdNo b hb p hpCore hpDvd

/-- No odd index from 283 to 651 divides the binary exponent in either core. -/
theorem core45_binary_excludes_index_interval {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 283 ≤ j) (hjHi : j < 653) :
    ¬ j ∣ padicValNat 2 n := by
  by_cases hOld : j < 593
  · exact OMA.Erdos1052Z11Core45BinaryIndicesBelow593.core45_binary_excludes_index_interval
      h hS hm4 he4 hb hCore hj hjLo hOld
  by_cases h593 : j = 593
  · subst j
    exact binary_not_dvd_593 h hS hm4
  have hjMod := Nat.odd_iff.mp hj
  exact core45_binary_not_dvd_of_small_index h hS hm4 he4 hb hCore hj (by omega) hjHi

/-- Both original cores require fourteen exteriors and binary exponent at least 1306. -/
theorem fourteen_exterior_and_binary_ge_1306 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 1306 ≤ padicValNat 2 n := by
  obtain ⟨hCount,hmLo⟩ := fourteen_exterior_and_binary_ge_1186 h hS hm4 he4 hb hCore
  refine ⟨hCount,le_of_not_gt fun hmHi => ?_⟩
  let j := padicValNat 2 n / 2
  have hjOdd : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hjLo : 283 ≤ j := by dsimp [j]; omega
  have hjHi : j < 653 := by dsimp [j]; omega
  have hjDvd : j ∣ padicValNat 2 n := ⟨2, by dsimp [j]; omega⟩
  exact core45_binary_excludes_index_interval h hS hm4 he4 hb hCore hjOdd hjLo hjHi hjDvd

end OMA.Erdos1052Z11Core45BinaryIndicesBelow653
