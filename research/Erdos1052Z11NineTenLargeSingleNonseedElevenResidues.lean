import Erdos1052Z11EightLargeSingleNonseedElevenResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTenLargeSingleNonseedElevenResidues

open OMA.Erdos1052Z11EightLargeSingleNonseedElevenResidues (eight_large_single_nonseed_eleven_residue)
open private checkElevenResidueWindow residue_of_checked_window
  from Erdos1052Z11EightLargeSingleNonseedElevenResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 470000

private def checkResidueBatch (batch : ℕ) : Bool :=
  (List.range (min 8 (158 - 8 * batch))).all
    (fun i => checkElevenResidueWindow (68798 + 1024 * (8 * batch + i)) 1024)

private theorem batches_checked_below_five {batch : ℕ} (hb : batch < 5) :
    checkResidueBatch batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨ batch = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batches_checked_five_to_nine {batch : ℕ} (hLo : 5 ≤ batch) (hHi : batch < 10) :
    checkResidueBatch batch = true := by
  have hCases : batch = 5 ∨ batch = 6 ∨ batch = 7 ∨ batch = 8 ∨ batch = 9 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batches_checked_ten_to_fourteen {batch : ℕ} (hLo : 10 ≤ batch) (hHi : batch < 15) :
    checkResidueBatch batch = true := by
  have hCases : batch = 10 ∨ batch = 11 ∨ batch = 12 ∨ batch = 13 ∨ batch = 14 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batches_checked_fifteen_to_nineteen {batch : ℕ}
    (hLo : 15 ≤ batch) (hHi : batch < 20) : checkResidueBatch batch = true := by
  have hCases : batch = 15 ∨ batch = 16 ∨ batch = 17 ∨ batch = 18 ∨ batch = 19 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batch_checked {batch : ℕ} (hb : batch < 20) :
    checkResidueBatch batch = true := by
  by_cases hFive : batch < 5
  · exact batches_checked_below_five hFive
  by_cases hTen : batch < 10
  · exact batches_checked_five_to_nine (by omega) hTen
  by_cases hFifteen : batch < 15
  · exact batches_checked_ten_to_fourteen (by omega) hFifteen
  exact batches_checked_fifteen_to_nineteen (by omega) hb

private theorem full_window_checked {i : ℕ} (hi : i < 158) :
    checkElevenResidueWindow (68798 + 1024 * i) 1024 = true := by
  have hBatch := batch_checked (batch := i / 8) (by omega)
  have hIndex := Nat.div_add_mod i 8
  have hOffset : i % 8 < min 8 (158 - 8 * (i / 8)) := by
    exact lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold checkResidueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 8) (List.mem_range.mpr hOffset)
  rwa [hIndex] at hWindow

private theorem last_window_checked : checkElevenResidueWindow 230590 82 = true := by
  decide +kernel

theorem nine_ten_large_single_nonseed_eleven_residue {t : ℕ} (ht : t ≤ 230671) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 3200 + 10 ^ 921 < 2 ^ 3200 := by
  by_cases hOld : t ≤ 68797
  · exact eight_large_single_nonseed_eleven_residue hOld
  by_cases hFull : t < 230590
  · let u := t - 68798
    have hu : 68798 + u = t := Nat.add_sub_of_le (by omega)
    have hi : u / 1024 < 158 := by omega
    have hIndex : 68798 + 1024 * (u / 1024) + u % 1024 = t := by
      have hSplit := Nat.div_add_mod u 1024
      omega
    have hBound := residue_of_checked_window (full_window_checked hi)
      (Nat.mod_lt u (by decide : 0 < (1024 : ℕ)))
    rwa [hIndex] at hBound
  · have hOffset : t - 230590 < 82 := by omega
    have hBound := residue_of_checked_window last_window_checked hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hBound

#print axioms nine_ten_large_single_nonseed_eleven_residue

end OMA.Erdos1052Z11NineTenLargeSingleNonseedElevenResidues
