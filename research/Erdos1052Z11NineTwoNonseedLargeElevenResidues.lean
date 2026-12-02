import Erdos1052Z11NineTwoNonseedValuationResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedLargeElevenResidues

open private checkResidueWindow residue_passes_of_checked_window
  from Erdos1052Z11NineTwoNonseedValuationResidues

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 65000000
set_option exponentiation.threshold 130000

private def checkResidueBatch (windows modulus : ℕ) (passes : ℕ → Bool) (batch : ℕ) : Bool :=
  (List.range (min 4 (windows - 4 * batch))).all (fun i =>
    checkResidueWindow modulus passes (5001 + 1024 * (4 * batch + i)) 1024)

private theorem full_window_checked {windows modulus i : ℕ} {passes : ℕ → Bool}
    (hBatches : ∀ b : ℕ, 4 * b < windows → checkResidueBatch windows modulus passes b = true)
    (hi : i < windows) :
    checkResidueWindow modulus passes (5001 + 1024 * i) 1024 = true := by
  have hBatch := hBatches (i / 4) (by omega)
  have hSplit := Nat.div_add_mod i 4
  have hOffset : i % 4 < min 4 (windows - 4 * (i / 4)) :=
    lt_min (Nat.mod_lt _ (by decide)) (by omega)
  unfold checkResidueBatch at hBatch
  have hWindow := List.all_eq_true.mp hBatch (i % 4) (List.mem_range.mpr hOffset)
  rwa [hSplit] at hWindow

private theorem residue_passes_in_range {windows modulus tail t : ℕ} {passes : ℕ → Bool}
    (hBatches : ∀ b : ℕ, 4 * b < windows → checkResidueBatch windows modulus passes b = true)
    (hTail : checkResidueWindow modulus passes (5001 + 1024 * windows) tail = true)
    (hLo : 5001 ≤ t) (hHi : t < 5001 + 1024 * windows + tail) :
    passes ((11 : ℕ) ^ (2 * t) % modulus) = true := by
  by_cases hFull : t < 5001 + 1024 * windows
  · let u := t - 5001
    have hu : 5001 + u = t := Nat.add_sub_of_le hLo
    have hBlock : u / 1024 < windows := by omega
    have hSplit := Nat.div_add_mod u 1024
    have hIndex : 5001 + 1024 * (u / 1024) + u % 1024 = t := by omega
    have hBound := residue_passes_of_checked_window (full_window_checked hBatches hBlock)
      (Nat.mod_lt u (by decide : 0 < (1024 : ℕ)))
    rwa [hIndex] at hBound
  · have hOffset : t - (5001 + 1024 * windows) < tail := by omega
    have hBound := residue_passes_of_checked_window hTail hOffset
    rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hFull)] at hBound

private def commonPass (residue : ℕ) : Bool :=
  decide (residue + (244 * 10 ^ 508 * 2 ^ 1712 * 11 ^ 2230 + 123) < 2 ^ 11142)

private theorem common_batch_00 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 0 = true := by
  decide +kernel

private theorem common_batch_01 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 1 = true := by
  decide +kernel

private theorem common_batch_02 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 2 = true := by
  decide +kernel

private theorem common_batch_03 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 3 = true := by
  decide +kernel

private theorem common_batch_04 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 4 = true := by
  decide +kernel

private theorem common_batch_05 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 5 = true := by
  decide +kernel

private theorem common_batch_06 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 6 = true := by
  decide +kernel

private theorem common_batch_07 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 7 = true := by
  decide +kernel

private theorem common_batch_08 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 8 = true := by
  decide +kernel

private theorem common_batch_09 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 9 = true := by
  decide +kernel

private theorem common_batch_10 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 10 = true := by
  decide +kernel

private theorem common_batch_11 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 11 = true := by
  decide +kernel

private theorem common_batch_12 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 12 = true := by
  decide +kernel

private theorem common_batch_13 :
    checkResidueBatch 56 (2 ^ 11142) commonPass 13 = true := by
  decide +kernel

private theorem common_batches_checked (batch : ℕ) (hBatch : 4 * batch < 56) :
    checkResidueBatch 56 (2 ^ 11142) commonPass batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨
      batch = 4 ∨ batch = 5 ∨ batch = 6 ∨ batch = 7 ∨
      batch = 8 ∨ batch = 9 ∨ batch = 10 ∨ batch = 11 ∨ batch = 12 ∨ batch = 13 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact common_batch_00
  · exact common_batch_01
  · exact common_batch_02
  · exact common_batch_03
  · exact common_batch_04
  · exact common_batch_05
  · exact common_batch_06
  · exact common_batch_07
  · exact common_batch_08
  · exact common_batch_09
  · exact common_batch_10
  · exact common_batch_11
  · exact common_batch_12
  · exact common_batch_13

private theorem common_tail_checked :
    checkResidueWindow (2 ^ 11142) commonPass 62345 289 = true := by
  decide +kernel

theorem two_nonseed_large_eleven_common_residue {t : ℕ} (hLo : 5001 ≤ t) (hHi : t ≤ 62633) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 11142 + (244 * 10 ^ 508 * 2 ^ 1712 * 11 ^ 2230 + 123) < 2 ^ 11142 :=
  of_decide_eq_true (residue_passes_in_range (passes := commonPass)
    (windows := 56) (tail := 289) common_batches_checked common_tail_checked hLo (by omega))

private def farPass (residue : ℕ) : Bool :=
  decide (residue + (244 * 10 ^ 487 * 2 ^ 1712 * 11 ^ 2292 + 123) < 2 ^ 11286)

private theorem far_batch_00 :
    checkResidueBatch 53 (2 ^ 11286) farPass 0 = true := by
  decide +kernel

private theorem far_batch_01 :
    checkResidueBatch 53 (2 ^ 11286) farPass 1 = true := by
  decide +kernel

private theorem far_batch_02 :
    checkResidueBatch 53 (2 ^ 11286) farPass 2 = true := by
  decide +kernel

private theorem far_batch_03 :
    checkResidueBatch 53 (2 ^ 11286) farPass 3 = true := by
  decide +kernel

private theorem far_batch_04 :
    checkResidueBatch 53 (2 ^ 11286) farPass 4 = true := by
  decide +kernel

private theorem far_batch_05 :
    checkResidueBatch 53 (2 ^ 11286) farPass 5 = true := by
  decide +kernel

private theorem far_batch_06 :
    checkResidueBatch 53 (2 ^ 11286) farPass 6 = true := by
  decide +kernel

private theorem far_batch_07 :
    checkResidueBatch 53 (2 ^ 11286) farPass 7 = true := by
  decide +kernel

private theorem far_batch_08 :
    checkResidueBatch 53 (2 ^ 11286) farPass 8 = true := by
  decide +kernel

private theorem far_batch_09 :
    checkResidueBatch 53 (2 ^ 11286) farPass 9 = true := by
  decide +kernel

private theorem far_batch_10 :
    checkResidueBatch 53 (2 ^ 11286) farPass 10 = true := by
  decide +kernel

private theorem far_batch_11 :
    checkResidueBatch 53 (2 ^ 11286) farPass 11 = true := by
  decide +kernel

private theorem far_batch_12 :
    checkResidueBatch 53 (2 ^ 11286) farPass 12 = true := by
  decide +kernel

private theorem far_batch_13 :
    checkResidueBatch 53 (2 ^ 11286) farPass 13 = true := by
  decide +kernel

private theorem far_batches_checked (batch : ℕ) (hBatch : 4 * batch < 53) :
    checkResidueBatch 53 (2 ^ 11286) farPass batch = true := by
  have hCases : batch = 0 ∨ batch = 1 ∨ batch = 2 ∨ batch = 3 ∨
      batch = 4 ∨ batch = 5 ∨ batch = 6 ∨ batch = 7 ∨
      batch = 8 ∨ batch = 9 ∨ batch = 10 ∨ batch = 11 ∨ batch = 12 ∨ batch = 13 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact far_batch_00
  · exact far_batch_01
  · exact far_batch_02
  · exact far_batch_03
  · exact far_batch_04
  · exact far_batch_05
  · exact far_batch_06
  · exact far_batch_07
  · exact far_batch_08
  · exact far_batch_09
  · exact far_batch_10
  · exact far_batch_11
  · exact far_batch_12
  · exact far_batch_13

private theorem far_tail_checked :
    checkResidueWindow (2 ^ 11286) farPass 59273 779 = true := by
  decide +kernel

theorem two_nonseed_large_eleven_far_residue {t : ℕ} (hLo : 5001 ≤ t) (hHi : t ≤ 60051) :
    (11 : ℕ) ^ (2 * t) % 2 ^ 11286 + (244 * 10 ^ 487 * 2 ^ 1712 * 11 ^ 2292 + 123) < 2 ^ 11286 :=
  of_decide_eq_true (residue_passes_in_range (passes := farPass)
    (windows := 53) (tail := 779) far_batches_checked far_tail_checked hLo (by omega))
#print axioms two_nonseed_large_eleven_common_residue
#print axioms two_nonseed_large_eleven_far_residue

end OMA.Erdos1052Z11NineTwoNonseedLargeElevenResidues
