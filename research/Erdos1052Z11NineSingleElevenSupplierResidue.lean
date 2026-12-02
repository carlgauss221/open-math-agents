import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NineSingleElevenSupplierResidue

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 250000

private def residueRun (modulus correction : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, r =>
    decide (r + correction < modulus) &&
      residueRun modulus correction len ((121 * r) % modulus)

private def checkResidueWindow (modulus correction start width : ℕ) : Bool :=
  residueRun modulus correction width ((11 : ℕ) ^ (2 * start) % modulus)

private theorem next_residue (modulus t : ℕ) :
    (121 * ((11 : ℕ) ^ (2 * t) % modulus)) % modulus =
      (11 : ℕ) ^ (2 * (t + 1)) % modulus := by
  have h := Nat.ModEq.mul_left 121 (Nat.mod_modEq ((11 : ℕ) ^ (2 * t)) modulus)
  rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add (11 : ℕ) 2 (2 * t)]
  exact h

private theorem residue_of_checked_window {modulus correction start width i : ℕ}
    (hCheck : checkResidueWindow modulus correction start width = true) (hi : i < width) :
    (11 : ℕ) ^ (2 * (start + i)) % modulus + correction < modulus := by
  induction width generalizing start i with
  | zero => omega
  | succ width ih =>
    unfold checkResidueWindow at hCheck
    rw [residueRun] at hCheck
    obtain ⟨hFirst,hRest⟩ := Bool.and_eq_true_iff.mp hCheck
    cases i with
    | zero => simpa only [Nat.add_zero] using (of_decide_eq_true hFirst)
    | succ i =>
      rw [next_residue] at hRest
      have hNext := ih (start := start + 1) (i := i) hRest (by omega)
      rwa [show start + 1 + i = start + (i + 1) by omega] at hNext

private def checkResidueBatch (batch : ℕ) : Bool :=
  (List.range (min 8 (122 - 8 * batch))).all (fun i =>
    checkResidueWindow (2 ^ 1715) (244 * 10 ^ 508 + 123) (1024 * (8 * batch + i)) 1024)

private theorem batches_checked_below_four {batch : ℕ} (hBatch : batch < 4) :
    checkResidueBatch batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batches_checked_four_to_seven {batch : ℕ} (hLo : 4 ≤ batch) (hHi : batch < 8) :
    checkResidueBatch batch = true := by
  have hCases : batch = 4 ∨ batch = 5 ∨ batch = 6 ∨ batch = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batches_checked_eight_to_eleven {batch : ℕ} (hLo : 8 ≤ batch) (hHi : batch < 12) :
    checkResidueBatch batch = true := by
  have hCases : batch = 8 ∨ batch = 9 ∨ batch = 10 ∨ batch = 11 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batches_checked_twelve_to_fifteen {batch : ℕ} (hLo : 12 ≤ batch) (hHi : batch < 16) :
    checkResidueBatch batch = true := by
  have hCases : batch = 12 ∨ batch = 13 ∨ batch = 14 ∨ batch = 15 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem batch_checked {batch : ℕ} (hBatch : batch < 16) :
    checkResidueBatch batch = true := by
  by_cases hFour : batch < 4
  · exact batches_checked_below_four hFour
  by_cases hEight : batch < 8
  · exact batches_checked_four_to_seven (by omega) hEight
  by_cases hTwelve : batch < 12
  · exact batches_checked_eight_to_eleven (by omega) hTwelve
  exact batches_checked_twelve_to_fifteen (by omega) hBatch

private theorem full_window_checked {i : ℕ} (hi : i < 122) :
    checkResidueWindow (2 ^ 1715) (244 * 10 ^ 508 + 123) (1024 * i) 1024 = true := by
  have hBatch := batch_checked (batch := i / 8) (by omega)
  have hOffset : i % 8 < min 8 (122 - 8 * (i / 8)) :=
    lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold checkResidueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 8) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod i 8] at hWindow

private theorem last_window_checked :
    checkResidueWindow (2 ^ 1715) (244 * 10 ^ 508 + 123) 124928 6 = true := by
  decide +kernel

/-- The correction stays below the modulus in the entire half-exponent window. -/
theorem nine_single_eleven_supplier_residue {t : ℕ} (ht : t ≤ 124933) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 1715 + (244 * 10 ^ 508 + 123) < 2 ^ 1715 := by
  by_cases hFull : t < 124928
  · have hBlock : t / 1024 < 122 := by omega
    have hBound := residue_of_checked_window (full_window_checked hBlock)
      (Nat.mod_lt t (by decide : 0 < (1024 : ℕ)))
    rwa [Nat.div_add_mod t 1024] at hBound
  · have hOffset : t - 124928 < 6 := by omega
    have hBound := residue_of_checked_window last_window_checked hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hBound

#print axioms nine_single_eleven_supplier_residue

end OMA.Erdos1052Z11NineSingleElevenSupplierResidue
