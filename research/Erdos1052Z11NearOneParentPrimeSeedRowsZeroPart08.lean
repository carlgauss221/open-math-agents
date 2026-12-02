import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_13_block_0000 :
    zeroSeedRowBlock 5236088174 0 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0064 :
    zeroSeedRowBlock 5236088174 64 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0128 :
    zeroSeedRowBlock 5236088174 128 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0192 :
    zeroSeedRowBlock 5236088174 192 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0256 :
    zeroSeedRowBlock 5236088174 256 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0320 :
    zeroSeedRowBlock 5236088174 320 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0384 :
    zeroSeedRowBlock 5236088174 384 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0448 :
    zeroSeedRowBlock 5236088174 448 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0512 :
    zeroSeedRowBlock 5236088174 512 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0576 :
    zeroSeedRowBlock 5236088174 576 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0640 :
    zeroSeedRowBlock 5236088174 640 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0704 :
    zeroSeedRowBlock 5236088174 704 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0768 :
    zeroSeedRowBlock 5236088174 768 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0832 :
    zeroSeedRowBlock 5236088174 832 64 = true := by decide +kernel

private theorem zero_multiplier_13_block_0896 :
    zeroSeedRowBlock 5236088174 896 27 = true := by decide +kernel

private theorem zero_multiplier_13_tail_end :
    zeroSeedRowTail 5236088174 923 = true := by decide +kernel

private theorem zero_multiplier_13_checked :
    oneParentPrimeSeedMultiplierCheck 5236088174 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail896 : zeroSeedRowTail 5236088174 896 = true :=
    zero_seed_row_tail_of_block (count := 27) zero_multiplier_13_block_0896 zero_multiplier_13_tail_end
  have hTail832 : zeroSeedRowTail 5236088174 832 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0832 hTail896
  have hTail768 : zeroSeedRowTail 5236088174 768 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0768 hTail832
  have hTail704 : zeroSeedRowTail 5236088174 704 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0704 hTail768
  have hTail640 : zeroSeedRowTail 5236088174 640 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0640 hTail704
  have hTail576 : zeroSeedRowTail 5236088174 576 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0576 hTail640
  have hTail512 : zeroSeedRowTail 5236088174 512 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0512 hTail576
  have hTail448 : zeroSeedRowTail 5236088174 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 5236088174 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 5236088174 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 5236088174 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 5236088174 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 5236088174 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 5236088174 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_13_block_0000 hTail64

def zeroSeedRowPart08 : List ℕ :=
  [5236088174]

theorem zero_seed_row_part_08_checked :
    zeroSeedRowPart08.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart08, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_13_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
