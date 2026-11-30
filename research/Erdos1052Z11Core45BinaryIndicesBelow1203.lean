import Erdos1052Z11BinaryIndex829
import Erdos1052Z11BinaryFactor1814
import Erdos1052Z11Core45BinaryIndicesBelow829
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45BinaryIndicesBelow1203

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryIndex829 (binary_not_dvd_829)
open OMA.Erdos1052Z11BinaryFactor1814
  (binaryFactor1814 binary_factor_1814_prime binary_factor_1814_dvd binary_factor_1814_successor)
open OMA.Erdos1052Z11BinaryIndexSquare (binary_not_dvd_of_squared_successor)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (small_binary_divisor_has_core_factor)
open OMA.Erdos1052Z11Core45BinaryIndicesBelow829 (fourteen_exterior_and_binary_ge_1658)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 4096

/-- The factor of the binary term at index 907 has a successor divisible by 25. -/
theorem binary_not_dvd_907 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) :
    ¬ 907 ∣ padicValNat 2 n :=
  binary_not_dvd_of_squared_successor h hS hm4
    (by decide : Odd 907) binary_factor_1814_prime
    (by decide +kernel : binaryFactor1814 ≠ 2) (by decide +kernel : binaryFactor1814 ≠ 11)
    binary_factor_1814_dvd (by decide : Nat.Prime 5) (by decide) (by decide)
    binary_factor_1814_successor

-- Small witnesses at odd half-indices 829 to 1201. Entries 0 and 39 instead
-- use the separate successor arguments for 829 and 907.
-- Data from the accepted binary divisor sieves and additional FactorDB factors.
private def smallWitnesses : Array ℕ :=
  #[
  1, 13, 29, 41, 13, 5564249, 107367629, 13, 41, 29,
  13, 149, 3413, 13, 4702664630197, 41233, 13, 62137, 41, 13,
  317, 53, 13, 29, 178909, 13, 292493, 3533, 13, 1982764321,
  29, 13, 229, 41, 13, 5581, 137, 13, 41, 1,
  13, 29153, 397, 13, 29, 3677, 13, 53, 41, 13,
  7433, 29, 13, 41, 802073, 13, 3383837, 277, 13, 189401,
  53, 13, 2809306768001, 41, 13, 29, 5581, 13, 41, 328781,
  13, 19421, 29, 13, 36716449417, 397, 13, 43644426217789, 41, 13,
  173, 27749, 13, 41, 3989, 13, 29, 137, 13, 229,
  12109, 13, 33449261, 29, 13, 207877, 88557457, 13, 41, 53,
  13, 32993, 78509, 13, 137, 4157, 13, 29, 41, 13,
  4640777, 92489, 13, 41, 29, 13, 49459577, 4253, 13, 389,
  25657, 13, 149, 41, 13, 53, 277, 13, 29, 4349,
  13, 13093, 13155349, 13, 114089, 29, 13, 132361, 41, 13,
  13309, 397, 13, 41, 67021, 13, 229, 40429, 13, 29,
  4517, 13, 397, 41, 13, 137, 29, 13, 41, 149,
  13, 36833, 152197, 13, 53, 229, 13, 37453253, 41, 13,
  29, 13152673, 13, 41, 397, 13, 1369961, 29, 13, 151937,
  10169, 13, 55665356141, 41, 13, 397, 10938709
  ]

private def smallWitness (i : ℕ) : ℕ := smallWitnesses[i]?.getD 1

private abbrev validRow (i : ℕ) : Prop :=
  (i = 0 ∨ i = 39) ∨
    let d := smallWitness i
    1 < d ∧ d < 25364273089539473407 ∧ d ∣ 2 ^ (2 * (829 + 2 * i)) + 1 ∧
    ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d

private theorem checked_first : ∀ i ∈ Finset.range 48, validRow i := by
  decide +kernel

private theorem checked_second : ∀ i ∈ Finset.range 48, validRow (48 + i) := by
  decide +kernel

private theorem checked_third : ∀ i ∈ Finset.range 48, validRow (96 + i) := by
  decide +kernel

private theorem checked_fourth : ∀ i ∈ Finset.range 43, validRow (144 + i) := by
  decide +kernel

private theorem checked_row {i : ℕ} (hi : i < 187) : validRow i := by
  by_cases h : i < 48
  · exact checked_first i (Finset.mem_range.mpr h)
  by_cases h' : i < 96
  · have hEq : i = 48 + (i - 48) := by omega
    exact hEq ▸ checked_second (i - 48) (Finset.mem_range.mpr (by omega))
  by_cases h'' : i < 144
  · have hEq : i = 96 + (i - 96) := by omega
    exact hEq ▸ checked_third (i - 96) (Finset.mem_range.mpr (by omega))
  · have hEq : i = 144 + (i - 144) := by omega
    exact hEq ▸ checked_fourth (i - 144) (Finset.mem_range.mpr (by omega))

/-- No odd index from 283 to 1201 divides the binary exponent in either core. -/
theorem core45_binary_excludes_index_interval {n b j : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hj : Odd j) (hjLo : 283 ≤ j) (hjHi : j < 1203) :
    ¬ j ∣ padicValNat 2 n := by
  by_cases hOld : j < 829
  · exact OMA.Erdos1052Z11Core45BinaryIndicesBelow829.core45_binary_excludes_index_interval
      h hS hm4 he4 hb hCore hj hjLo hOld
  have hjMod := Nat.odd_iff.mp hj
  let i := (j - 829) / 2
  have hi : i < 187 := by dsimp [i]; omega
  have hjEq : 829 + 2 * i = j := by dsimp [i]; omega
  rcases checked_row hi with (h829 | h907) | ⟨hd,hdSmall,hdPow,hdNo⟩
  · have hjEq' : j = 829 := by omega
    rw [hjEq']
    exact binary_not_dvd_829 h hS hm4
  · have hjEq' : j = 907 := by omega
    rw [hjEq']
    exact binary_not_dvd_907 h hS hm4
  · intro hjDvd
    rw [hjEq] at hdPow
    have hdSeed := hdPow.trans (binary_seed_dvd_of_odd_index hm4 hj hjDvd)
    obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
    obtain ⟨p,hpCore,_,hpDvd⟩ :=
      small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hdSeed
    exact hdNo b hb p hpCore hpDvd

/-- Both original cores require fourteen exteriors and binary exponent at least 2406. -/
theorem fourteen_exterior_and_binary_ge_2406 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 2406 ≤ padicValNat 2 n := by
  obtain ⟨hCount,hmLo⟩ := fourteen_exterior_and_binary_ge_1658 h hS hm4 he4 hb hCore
  refine ⟨hCount,le_of_not_gt fun hmHi => ?_⟩
  let j := padicValNat 2 n / 2
  have hjOdd : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have hjLo : 283 ≤ j := by dsimp [j]; omega
  have hjHi : j < 1203 := by dsimp [j]; omega
  have hjDvd : j ∣ padicValNat 2 n := ⟨2, by dsimp [j]; omega⟩
  exact core45_binary_excludes_index_interval h hS hm4 he4 hb hCore hjOdd hjLo hjHi hjDvd

end OMA.Erdos1052Z11Core45BinaryIndicesBelow1203
