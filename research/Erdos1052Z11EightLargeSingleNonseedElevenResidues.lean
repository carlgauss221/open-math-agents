import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11EightLargeSingleNonseedElevenResidues

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 140000

private def residueRun : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, r => decide (r + 10 ^ 921 < 2 ^ 3200) && residueRun len ((121 * r) % 2 ^ 3200)

private def checkElevenResidueWindow (start width : ℕ) : Bool :=
  residueRun width ((11 : ℕ) ^ (2 * start) % 2 ^ 3200)

private theorem next_residue (t : ℕ) :
    (121 * ((11 : ℕ) ^ (2 * t) % 2 ^ 3200)) % 2 ^ 3200 =
      (11 : ℕ) ^ (2 * (t + 1)) % 2 ^ 3200 := by
  have h := Nat.ModEq.mul_left 121 (Nat.mod_modEq ((11 : ℕ) ^ (2 * t)) (2 ^ 3200))
  rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add (11 : ℕ) 2 (2 * t)]
  exact h

private theorem residue_of_checked_window {start width i : ℕ}
    (hCheck : checkElevenResidueWindow start width = true) (hi : i < width) :
    (11 : ℕ) ^ (2 * (start + i)) % 2 ^ 3200 + 10 ^ 921 < 2 ^ 3200 := by
  induction width generalizing start i with
  | zero => omega
  | succ width ih =>
      unfold checkElevenResidueWindow at hCheck
      rw [residueRun] at hCheck
      obtain ⟨hFirst, hRest⟩ := Bool.and_eq_true_iff.mp hCheck
      cases i with
      | zero => simpa only [Nat.add_zero] using (of_decide_eq_true hFirst)
      | succ i =>
          rw [next_residue] at hRest
          have hNext := ih (start := start + 1) (i := i) hRest (by omega)
          rwa [show start + 1 + i = start + (i + 1) by omega] at hNext

private def checkElevenResidueBatch (batch : ℕ) : Bool :=
  (List.range (min 8 (67 - 8 * batch))).all
    (fun i => checkElevenResidueWindow (1024 * (8 * batch + i)) 1024)

private theorem batch_checked {batch : ℕ} (hBatch : batch < 9) :
    checkElevenResidueBatch batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨ batch = 4 ∨
      batch = 5 ∨ batch = 6 ∨ batch = 7 ∨ batch = 8 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem full_window_checked {i : ℕ} (hi : i < 67) :
    checkElevenResidueWindow (1024 * i) 1024 = true := by
  have hBatch := batch_checked (batch := i / 8) (by omega)
  have hIndex := Nat.div_add_mod i 8
  have hOffset : i % 8 < min 8 (67 - 8 * (i / 8)) := by
    exact lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold checkElevenResidueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 8) (List.mem_range.mpr hOffset)
  rwa [hIndex] at hWindow

private theorem last_window_checked : checkElevenResidueWindow 68608 190 = true := by
  decide +kernel

/-- Every admissible half-exponent has room for the correction below the modulus. -/
theorem eight_large_single_nonseed_eleven_residue {t : ℕ} (ht : t ≤ 68797) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 3200 + 10 ^ 921 < 2 ^ 3200 := by
  by_cases hFull : t < 68608
  · have hBlock : t / 1024 < 67 := by omega
    have hBound := residue_of_checked_window (full_window_checked hBlock)
      (Nat.mod_lt t (by decide : 0 < (1024 : ℕ)))
    rwa [Nat.div_add_mod t 1024] at hBound
  · have hOffset : t - 68608 < 190 := by omega
    have hBound := residue_of_checked_window last_window_checked hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hBound

#print axioms eight_large_single_nonseed_eleven_residue

end OMA.Erdos1052Z11EightLargeSingleNonseedElevenResidues
