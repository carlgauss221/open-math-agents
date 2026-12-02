import Erdos1052Z11NineSingleElevenRemainingHalfIndices
import Erdos1052Z11NineTwoNonseedRelativeBinaryCheck

namespace OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryRows

open OMA.Erdos1052Z11NineSingleElevenRemainingHalfIndices (remainingSingleElevenRowsLow)
open OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryCheck (relativeBinaryGapCheck)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 500000

private def lowRowPass (row : Nat × Nat) : Bool :=
  relativeBinaryGapCheck row.1 row.2

private def lowBlockCheck (start count : Nat) : Bool :=
  ((remainingSingleElevenRowsLow.drop start).take count).all lowRowPass

private def lowTailCheck (start : Nat) : Bool :=
  (remainingSingleElevenRowsLow.drop start).all lowRowPass

private theorem low_tail_checked_of_block {start count : Nat}
    (hBlock : lowBlockCheck start count = true)
    (hTail : lowTailCheck (start + count) = true) :
    lowTailCheck start = true := by
  have hSplit := List.take_append_drop count (remainingSingleElevenRowsLow.drop start)
  unfold lowBlockCheck at hBlock
  unfold lowTailCheck at hTail ⊢
  rw [← hSplit, List.all_append, List.drop_drop, hBlock, hTail]
  rfl

private theorem block00_checked : lowBlockCheck 0 16 = true := by
  decide +kernel

private theorem block01_checked : lowBlockCheck 16 16 = true := by
  decide +kernel

private theorem block02_checked : lowBlockCheck 32 16 = true := by
  decide +kernel

private theorem block03_checked : lowBlockCheck 48 16 = true := by
  decide +kernel

private theorem block04_checked : lowBlockCheck 64 16 = true := by
  decide +kernel

private theorem block05_checked : lowBlockCheck 80 16 = true := by
  decide +kernel

private theorem block06_checked : lowBlockCheck 96 16 = true := by
  decide +kernel

private theorem block07_checked : lowBlockCheck 112 16 = true := by
  decide +kernel

private theorem block08_checked : lowBlockCheck 128 16 = true := by
  decide +kernel

private theorem block09_checked : lowBlockCheck 144 16 = true := by
  decide +kernel

private theorem block10_checked : lowBlockCheck 160 16 = true := by
  decide +kernel

private theorem block11_checked : lowBlockCheck 176 16 = true := by
  decide +kernel

private theorem block12_checked : lowBlockCheck 192 16 = true := by
  decide +kernel

private theorem block13_checked : lowBlockCheck 208 16 = true := by
  decide +kernel

private theorem block14_checked : lowBlockCheck 224 12 = true := by
  decide +kernel

private theorem tail_end_checked : lowTailCheck 236 = true := by
  decide +kernel

private theorem low_rows_checked : remainingSingleElevenRowsLow.all lowRowPass = true := by
  change lowTailCheck 0 = true
  have hTail224 : lowTailCheck 224 = true :=
    low_tail_checked_of_block (count := 12) block14_checked tail_end_checked
  have hTail208 : lowTailCheck 208 = true :=
    low_tail_checked_of_block (count := 16) block13_checked hTail224
  have hTail192 : lowTailCheck 192 = true :=
    low_tail_checked_of_block (count := 16) block12_checked hTail208
  have hTail176 : lowTailCheck 176 = true :=
    low_tail_checked_of_block (count := 16) block11_checked hTail192
  have hTail160 : lowTailCheck 160 = true :=
    low_tail_checked_of_block (count := 16) block10_checked hTail176
  have hTail144 : lowTailCheck 144 = true :=
    low_tail_checked_of_block (count := 16) block09_checked hTail160
  have hTail128 : lowTailCheck 128 = true :=
    low_tail_checked_of_block (count := 16) block08_checked hTail144
  have hTail112 : lowTailCheck 112 = true :=
    low_tail_checked_of_block (count := 16) block07_checked hTail128
  have hTail96 : lowTailCheck 96 = true :=
    low_tail_checked_of_block (count := 16) block06_checked hTail112
  have hTail80 : lowTailCheck 80 = true :=
    low_tail_checked_of_block (count := 16) block05_checked hTail96
  have hTail64 : lowTailCheck 64 = true :=
    low_tail_checked_of_block (count := 16) block04_checked hTail80
  have hTail48 : lowTailCheck 48 = true :=
    low_tail_checked_of_block (count := 16) block03_checked hTail64
  have hTail32 : lowTailCheck 32 = true :=
    low_tail_checked_of_block (count := 16) block02_checked hTail48
  have hTail16 : lowTailCheck 16 = true :=
    low_tail_checked_of_block (count := 16) block01_checked hTail32
  exact low_tail_checked_of_block (count := 16) block00_checked hTail16

/-- The lower half of the remaining half-index table passes the checked gap bounds. -/
theorem relative_binary_gap_low {t B : Nat}
    (h : (t,B) ∈ remainingSingleElevenRowsLow) : relativeBinaryGapCheck t B = true :=
  List.all_eq_true.mp low_rows_checked (t,B) h

#print axioms relative_binary_gap_low

end OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryRows
