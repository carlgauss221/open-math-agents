import Erdos1052Z11NineSingleElevenChainResidueSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedValuationResidues

open private next_residue from Erdos1052Z11NineSingleElevenChainResidueSupport

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 130000

private def residueRun (modulus : ℕ) (passes : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, residue =>
    passes residue && residueRun modulus passes len ((121 * residue) % modulus)

private def checkResidueWindow (modulus : ℕ) (passes : ℕ → Bool) (start width : ℕ) : Bool :=
  residueRun modulus passes width ((11 : ℕ) ^ (2 * start) % modulus)

private theorem residue_passes_of_checked_window {modulus start width i : ℕ} {passes : ℕ → Bool}
    (hCheck : checkResidueWindow modulus passes start width = true) (hi : i < width) :
    passes ((11 : ℕ) ^ (2 * (start + i)) % modulus) = true := by
  induction width generalizing start i with
  | zero => omega
  | succ width ih =>
    unfold checkResidueWindow at hCheck
    rw [residueRun] at hCheck
    obtain ⟨hFirst,hRest⟩ := Bool.and_eq_true_iff.mp hCheck
    cases i with
    | zero => simpa only [Nat.add_zero] using hFirst
    | succ i =>
      rw [next_residue] at hRest
      have hNext := ih (start := start + 1) (i := i) hRest (by omega)
      rwa [show start + 1 + i = start + (i + 1) by omega] at hNext

private def checkResidueBatch (modulus : ℕ) (passes : ℕ → Bool) (batch : ℕ) : Bool :=
  (List.range 8).all (fun i =>
    checkResidueWindow modulus passes (5001 + 1024 * (8 * batch + i)) 1024)

private theorem full_window_checked {modulus i : ℕ} {passes : ℕ → Bool}
    (hBatches : ∀ b : ℕ, b < 7 → checkResidueBatch modulus passes b = true)
    (hi : i < 56) :
    checkResidueWindow modulus passes (5001 + 1024 * i) 1024 = true := by
  have hBatch := hBatches (i / 8) (by omega)
  have hOffset : i % 8 < 8 := Nat.mod_lt i (by decide)
  unfold checkResidueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 8) (List.mem_range.mpr hOffset)
  rwa [Nat.div_add_mod i 8] at hWindow

private theorem residue_passes_in_range {modulus t : ℕ} {passes : ℕ → Bool}
    (hBatches : ∀ b : ℕ, b < 7 → checkResidueBatch modulus passes b = true)
    (hTail : checkResidueWindow modulus passes 62345 289 = true)
    (hLo : 5001 ≤ t) (hHi : t ≤ 62633) :
    passes ((11 : ℕ) ^ (2 * t) % modulus) = true := by
  by_cases hFull : t < 62345
  · let u := t - 5001
    have hu : 5001 + u = t := Nat.add_sub_of_le hLo
    have hBlock : u / 1024 < 56 := by omega
    have hSplit := Nat.div_add_mod u 1024
    have hIndex : 5001 + 1024 * (u / 1024) + u % 1024 = t := by omega
    have hBound := residue_passes_of_checked_window (full_window_checked hBatches hBlock)
      (Nat.mod_lt u (by decide : 0 < (1024 : ℕ)))
    rwa [hIndex] at hBound
  · have hOffset : t - 62345 < 289 := by omega
    have hBound := residue_passes_of_checked_window hTail hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hBound

private def negativePass (residue : ℕ) : Bool :=
  decide (244 * 10 ^ 508 - 123 < residue)

private def positivePass (residue : ℕ) : Bool :=
  decide (residue + (244 * 10 ^ 508 * 2 ^ 1712 * 11 ^ 490 + 123) < 2 ^ 5121)

private theorem negative_batch_0 :
    checkResidueBatch (2 ^ 1715) negativePass 0 = true := by
  decide +kernel

private theorem negative_batch_1 :
    checkResidueBatch (2 ^ 1715) negativePass 1 = true := by
  decide +kernel

private theorem negative_batch_2 :
    checkResidueBatch (2 ^ 1715) negativePass 2 = true := by
  decide +kernel

private theorem negative_batch_3 :
    checkResidueBatch (2 ^ 1715) negativePass 3 = true := by
  decide +kernel

private theorem negative_batch_4 :
    checkResidueBatch (2 ^ 1715) negativePass 4 = true := by
  decide +kernel

private theorem negative_batch_5 :
    checkResidueBatch (2 ^ 1715) negativePass 5 = true := by
  decide +kernel

private theorem negative_batch_6 :
    checkResidueBatch (2 ^ 1715) negativePass 6 = true := by
  decide +kernel

private theorem negative_batches_checked (batch : ℕ) (hBatch : batch < 7) :
    checkResidueBatch (2 ^ 1715) negativePass batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨
      batch = 4 ∨ batch = 5 ∨ batch = 6 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact negative_batch_0
  · exact negative_batch_1
  · exact negative_batch_2
  · exact negative_batch_3
  · exact negative_batch_4
  · exact negative_batch_5
  · exact negative_batch_6

private theorem negative_tail_checked :
    checkResidueWindow (2 ^ 1715) negativePass 62345 289 = true := by
  decide +kernel

theorem two_nonseed_negative_residue {t : ℕ} (hLo : 5001 ≤ t) (hHi : t ≤ 62633) :
    244 * 10 ^ 508 - 123 < (11 : ℕ) ^ (2 * t) % 2 ^ 1715 :=
  of_decide_eq_true (residue_passes_in_range (passes := negativePass)
    negative_batches_checked negative_tail_checked hLo hHi)

private theorem positive_batch_0 :
    checkResidueBatch (2 ^ 5121) positivePass 0 = true := by
  decide +kernel

private theorem positive_batch_1 :
    checkResidueBatch (2 ^ 5121) positivePass 1 = true := by
  decide +kernel

private theorem positive_batch_2 :
    checkResidueBatch (2 ^ 5121) positivePass 2 = true := by
  decide +kernel

private theorem positive_batch_3 :
    checkResidueBatch (2 ^ 5121) positivePass 3 = true := by
  decide +kernel

private theorem positive_batch_4 :
    checkResidueBatch (2 ^ 5121) positivePass 4 = true := by
  decide +kernel

private theorem positive_batch_5 :
    checkResidueBatch (2 ^ 5121) positivePass 5 = true := by
  decide +kernel

private theorem positive_batch_6 :
    checkResidueBatch (2 ^ 5121) positivePass 6 = true := by
  decide +kernel

private theorem positive_batches_checked (batch : ℕ) (hBatch : batch < 7) :
    checkResidueBatch (2 ^ 5121) positivePass batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨
      batch = 4 ∨ batch = 5 ∨ batch = 6 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact positive_batch_0
  · exact positive_batch_1
  · exact positive_batch_2
  · exact positive_batch_3
  · exact positive_batch_4
  · exact positive_batch_5
  · exact positive_batch_6

private theorem positive_tail_checked :
    checkResidueWindow (2 ^ 5121) positivePass 62345 289 = true := by
  decide +kernel

theorem two_nonseed_positive_residue {t : ℕ} (hLo : 5001 ≤ t) (hHi : t ≤ 62633) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 5121 + (244 * 10 ^ 508 * 2 ^ 1712 * 11 ^ 490 + 123) < 2 ^ 5121 :=
  of_decide_eq_true (residue_passes_in_range (passes := positivePass)
    positive_batches_checked positive_tail_checked hLo hHi)

#print axioms two_nonseed_negative_residue
#print axioms two_nonseed_positive_residue

end OMA.Erdos1052Z11NineTwoNonseedValuationResidues
