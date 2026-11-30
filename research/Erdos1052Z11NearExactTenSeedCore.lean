import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear1
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear2
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear3
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear4
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear5
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear6
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear7
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear8
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear9
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear10
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear11
import Erdos1052Z11NearExactTenSeedCoreRowsFirstNear12
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther1
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther2
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther3
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther4
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther5
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther6
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther7
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther8
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther9
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther10
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther11
import Erdos1052Z11NearExactTenSeedCoreRowsFirstFarther12
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear1
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear2
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear3
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear4
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear5
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear6
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear7
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear8
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear9
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear10
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear11
import Erdos1052Z11NearExactTenSeedCoreRowsSecondNear12
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther1
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther2
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther3
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther4
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther5
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther6
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther7
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther8
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther9
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther10
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther11
import Erdos1052Z11NearExactTenSeedCoreRowsSecondFarther12
import Erdos1052Z11NearExactTenSeedCoreMultiplierCover

namespace OMA.Erdos1052Z11NearExactTenSeedCore

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem firstNear_rows (i : ℕ) (hi : i < (seedCoreMultiplierList 57541523965341613 25364273089539473407).length) :
    seedCoreRowsAt 57541523965341613 25364273089539473407 (seedCoreMultiplierList 57541523965341613 25364273089539473407)[i] = true := by
  by_cases h1 : i < 1
  · exact seed_core_rows_at_of_group firstNear_rows_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 3
  · exact seed_core_rows_at_of_group firstNear_rows_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 5
  · exact seed_core_rows_at_of_group firstNear_rows_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 7
  · exact seed_core_rows_at_of_group firstNear_rows_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 9
  · exact seed_core_rows_at_of_group firstNear_rows_5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 12
  · exact seed_core_rows_at_of_group firstNear_rows_6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 16
  · exact seed_core_rows_at_of_group firstNear_rows_7 hi (Nat.le_of_not_gt h6) h7
  by_cases h8 : i < 21
  · exact seed_core_rows_at_of_group firstNear_rows_8 hi (Nat.le_of_not_gt h7) h8
  by_cases h9 : i < 27
  · exact seed_core_rows_at_of_group firstNear_rows_9 hi (Nat.le_of_not_gt h8) h9
  by_cases h10 : i < 35
  · exact seed_core_rows_at_of_group firstNear_rows_10 hi (Nat.le_of_not_gt h9) h10
  by_cases h11 : i < 49
  · exact seed_core_rows_at_of_group firstNear_rows_11 hi (Nat.le_of_not_gt h10) h11
  exact seed_core_rows_at_of_group firstNear_rows_12 hi (Nat.le_of_not_gt h11) hi

private theorem firstFarther_rows (i : ℕ) (hi : i < (seedCoreMultiplierList 57541523965341613 40509232342592651263).length) :
    seedCoreRowsAt 57541523965341613 40509232342592651263 (seedCoreMultiplierList 57541523965341613 40509232342592651263)[i] = true := by
  by_cases h1 : i < 1
  · exact seed_core_rows_at_of_group firstFarther_rows_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 3
  · exact seed_core_rows_at_of_group firstFarther_rows_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 5
  · exact seed_core_rows_at_of_group firstFarther_rows_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 7
  · exact seed_core_rows_at_of_group firstFarther_rows_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 9
  · exact seed_core_rows_at_of_group firstFarther_rows_5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 12
  · exact seed_core_rows_at_of_group firstFarther_rows_6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 16
  · exact seed_core_rows_at_of_group firstFarther_rows_7 hi (Nat.le_of_not_gt h6) h7
  by_cases h8 : i < 21
  · exact seed_core_rows_at_of_group firstFarther_rows_8 hi (Nat.le_of_not_gt h7) h8
  by_cases h9 : i < 27
  · exact seed_core_rows_at_of_group firstFarther_rows_9 hi (Nat.le_of_not_gt h8) h9
  by_cases h10 : i < 35
  · exact seed_core_rows_at_of_group firstFarther_rows_10 hi (Nat.le_of_not_gt h9) h10
  by_cases h11 : i < 49
  · exact seed_core_rows_at_of_group firstFarther_rows_11 hi (Nat.le_of_not_gt h10) h11
  exact seed_core_rows_at_of_group firstFarther_rows_12 hi (Nat.le_of_not_gt h11) hi

private theorem secondNear_rows (i : ℕ) (hi : i < (seedCoreMultiplierList 57541523968855453 25364273089539473407).length) :
    seedCoreRowsAt 57541523968855453 25364273089539473407 (seedCoreMultiplierList 57541523968855453 25364273089539473407)[i] = true := by
  by_cases h1 : i < 1
  · exact seed_core_rows_at_of_group secondNear_rows_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 3
  · exact seed_core_rows_at_of_group secondNear_rows_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 5
  · exact seed_core_rows_at_of_group secondNear_rows_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 7
  · exact seed_core_rows_at_of_group secondNear_rows_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 9
  · exact seed_core_rows_at_of_group secondNear_rows_5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 12
  · exact seed_core_rows_at_of_group secondNear_rows_6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 16
  · exact seed_core_rows_at_of_group secondNear_rows_7 hi (Nat.le_of_not_gt h6) h7
  by_cases h8 : i < 21
  · exact seed_core_rows_at_of_group secondNear_rows_8 hi (Nat.le_of_not_gt h7) h8
  by_cases h9 : i < 27
  · exact seed_core_rows_at_of_group secondNear_rows_9 hi (Nat.le_of_not_gt h8) h9
  by_cases h10 : i < 34
  · exact seed_core_rows_at_of_group secondNear_rows_10 hi (Nat.le_of_not_gt h9) h10
  by_cases h11 : i < 44
  · exact seed_core_rows_at_of_group secondNear_rows_11 hi (Nat.le_of_not_gt h10) h11
  exact seed_core_rows_at_of_group secondNear_rows_12 hi (Nat.le_of_not_gt h11) hi

private theorem secondFarther_rows (i : ℕ) (hi : i < (seedCoreMultiplierList 57541523968855453 40509232342592651263).length) :
    seedCoreRowsAt 57541523968855453 40509232342592651263 (seedCoreMultiplierList 57541523968855453 40509232342592651263)[i] = true := by
  by_cases h1 : i < 1
  · exact seed_core_rows_at_of_group secondFarther_rows_1 hi (Nat.zero_le i) h1
  by_cases h2 : i < 3
  · exact seed_core_rows_at_of_group secondFarther_rows_2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 5
  · exact seed_core_rows_at_of_group secondFarther_rows_3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 7
  · exact seed_core_rows_at_of_group secondFarther_rows_4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 9
  · exact seed_core_rows_at_of_group secondFarther_rows_5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 12
  · exact seed_core_rows_at_of_group secondFarther_rows_6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 16
  · exact seed_core_rows_at_of_group secondFarther_rows_7 hi (Nat.le_of_not_gt h6) h7
  by_cases h8 : i < 21
  · exact seed_core_rows_at_of_group secondFarther_rows_8 hi (Nat.le_of_not_gt h7) h8
  by_cases h9 : i < 27
  · exact seed_core_rows_at_of_group secondFarther_rows_9 hi (Nat.le_of_not_gt h8) h9
  by_cases h10 : i < 34
  · exact seed_core_rows_at_of_group secondFarther_rows_10 hi (Nat.le_of_not_gt h9) h10
  by_cases h11 : i < 44
  · exact seed_core_rows_at_of_group secondFarther_rows_11 hi (Nat.le_of_not_gt h10) h11
  exact seed_core_rows_at_of_group secondFarther_rows_12 hi (Nat.le_of_not_gt h11) hi

private theorem seed_core_rows {b c d : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ seedCoreMultiplierList b c) : seedCoreRowsAt b c d = true := by
  obtain ⟨i, hi, hD⟩ := List.mem_iff_getElem.mp hd
  rw [← hD]
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact firstNear_rows i hi
  · exact firstFarther_rows i hi
  · exact secondNear_rows i hi
  · exact secondFarther_rows i hi

/-- All raw successor forms supported on at most three available core factors
appear in the certified ordered catalog. -/
theorem near_seed_core_mem_of_shape {b c v a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hLo : coreFloor < v) (hHi : v < coreUpper)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (haHi : a ≤ 97) (hj : j ≤ 27)
    (hShape : v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    v ∈ (nearSeedCoreTree b c).toList := by
  let d := ∏ d ∈ F, d
  change v + 1 = 2 ^ a * 11 ^ j * d at hShape
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * d ≤ coreUpper := calc
    2 * d ≤ 2 ^ a * d := Nat.mul_le_mul_right d hTwo
    _ ≤ 2 ^ a * 11 ^ j * d := Nat.mul_le_mul_right d
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    _ ≤ coreUpper := hShape ▸ Nat.succ_le_of_lt hHi
  have hd : d ∈ seedCoreMultiplierList b c := seed_core_multiplier_mem hb hc hF hCard hTwice
  have hRows := seed_core_rows hb hc hd
  have hRow := List.all_eq_true.mp hRows j (List.mem_range.mpr (by omega))
  exact CoreTree.row_covered hLo hHi ha haHi hShape hRow

/-- A certified indexed gap excludes every admissible core-supported successor
at or below its upper endpoint. -/
theorem near_seed_core_gap_excludes {b c v a j i lo hi : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hLo : coreFloor < v) (hHi : v < coreUpper)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (haHi : a ≤ 97) (hj : j ≤ 27)
    (hShape : v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d)
    (hGap : nearSeedCoreGapOK b c i lo hi = true) (hlo : lo < v) : hi < v :=
  CoreTree.gap_excludes (near_seed_core_tree_valid b c) hGap
    (near_seed_core_mem_of_shape hb hc hLo hHi hF hCard ha haHi hj hShape) hlo

end OMA.Erdos1052Z11NearExactTenSeedCore
