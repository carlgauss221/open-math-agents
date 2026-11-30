import Erdos1052Z11BinaryFactor1514
import Erdos1052Z11BinaryIndexSecondSuccessor
import Erdos1052Z11Core45BinaryIndicesBelow757
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45BinaryIndicesBelow829

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryFactor1514
  (binaryFactor1514 binary_factor_1514_prime binary_factor_1514_dvd binary_factor_1514_successor)
open OMA.Erdos1052Z11BinaryIndexSecondSuccessor (binary_not_dvd_of_squared_second_successor)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (small_binary_divisor_has_core_factor)
open OMA.Erdos1052Z11Core45BinaryIndicesBelow757
  (fourteen_exterior_and_binary_ge_1514)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2048

/-- A binary seed prime at index 757 would supply 32507, whose successor repeats 3. -/
theorem binary_not_dvd_757 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) :
    ¬ 757 ∣ padicValNat 2 n :=
  binary_not_dvd_of_squared_second_successor h hS hm4
    (by decide : Odd 757) binary_factor_1514_prime
    (by decide +kernel : binaryFactor1514 ≠ 2) (by decide +kernel : binaryFactor1514 ≠ 11)
    binary_factor_1514_dvd (by norm_num : Nat.Prime 32507) (by decide) (by decide)
    binary_factor_1514_successor (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)

-- Witnesses at odd half-indices 759 to 827, taken from the accepted
-- binary divisor sieves and checked against both 45-prime cores.
private def smallWitnesses : Array ℕ :=
  #[
  13, 82189, 29, 13, 53, 1508116661, 13, 961613, 41, 13,
  229, 397, 13, 41, 406093, 13, 29, 53, 13, 1131019499249,
  137, 13, 293, 29, 13, 6473, 5336381, 13, 41, 173,
  13, 441085379960554789, 19753, 13, 36389
  ]

private def smallWitness (i : ℕ) : ℕ := smallWitnesses[i]?.getD 1

private theorem checked_small_witnesses :
    ∀ i ∈ Finset.range 35, let d := smallWitness i
      1 < d ∧ d < 25364273089539473407 ∧ d ∣ 2 ^ (2 * (759 + 2 * i)) + 1 ∧
      ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d := by
  decide +kernel

private theorem core45_binary_not_dvd_of_small_index {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 759 ≤ j) (hjHi : j < 829) :
    ¬ j ∣ padicValNat 2 n := by
  intro hjDvd
  have hjMod := Nat.odd_iff.mp hj
  let i := (j - 759) / 2
  have hi : i ∈ Finset.range 35 := Finset.mem_range.mpr (by dsimp [i]; omega)
  have hjEq : 759 + 2 * i = j := by dsimp [i]; omega
  obtain ⟨hd,hdSmall,hdPow,hdNo⟩ := checked_small_witnesses i hi
  rw [hjEq] at hdPow
  have hdSeed := hdPow.trans (binary_seed_dvd_of_odd_index hm4 hj hjDvd)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p,hpCore,_,hpDvd⟩ :=
    small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hdSeed
  exact hdNo b hb p hpCore hpDvd

/-- No odd index from 283 to 827 divides the binary exponent in either core. -/
theorem core45_binary_excludes_index_interval {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 283 ≤ j) (hjHi : j < 829) :
    ¬ j ∣ padicValNat 2 n := by
  by_cases hOld : j < 757
  · exact OMA.Erdos1052Z11Core45BinaryIndicesBelow757.core45_binary_excludes_index_interval
      h hS hm4 he4 hb hCore hj hjLo hOld
  by_cases h757 : j = 757
  · subst j
    exact binary_not_dvd_757 h hS hm4
  have hjMod := Nat.odd_iff.mp hj
  exact core45_binary_not_dvd_of_small_index h hS hm4 he4 hb hCore hj (by omega) hjHi

/-- Both original cores require fourteen exteriors and binary exponent at least 1658. -/
theorem fourteen_exterior_and_binary_ge_1658 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 1658 ≤ padicValNat 2 n := by
  obtain ⟨hCount,hmLo⟩ := fourteen_exterior_and_binary_ge_1514 h hS hm4 he4 hb hCore
  refine ⟨hCount,le_of_not_gt fun hmHi => ?_⟩
  let j := padicValNat 2 n / 2
  have hjOdd : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hjLo : 283 ≤ j := by dsimp [j]; omega
  have hjHi : j < 829 := by dsimp [j]; omega
  have hjDvd : j ∣ padicValNat 2 n := ⟨2, by dsimp [j]; omega⟩
  exact core45_binary_excludes_index_interval h hS hm4 he4 hb hCore hjOdd hjLo hjHi hjDvd

end OMA.Erdos1052Z11Core45BinaryIndicesBelow829
