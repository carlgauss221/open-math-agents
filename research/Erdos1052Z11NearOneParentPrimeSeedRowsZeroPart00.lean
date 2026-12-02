import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_00_block_0000 :
    zeroSeedRowBlock 2 0 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0064 :
    zeroSeedRowBlock 2 64 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0128 :
    zeroSeedRowBlock 2 128 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0192 :
    zeroSeedRowBlock 2 192 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0256 :
    zeroSeedRowBlock 2 256 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0320 :
    zeroSeedRowBlock 2 320 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0384 :
    zeroSeedRowBlock 2 384 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0448 :
    zeroSeedRowBlock 2 448 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0512 :
    zeroSeedRowBlock 2 512 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0576 :
    zeroSeedRowBlock 2 576 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0640 :
    zeroSeedRowBlock 2 640 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0704 :
    zeroSeedRowBlock 2 704 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0768 :
    zeroSeedRowBlock 2 768 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0832 :
    zeroSeedRowBlock 2 832 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0896 :
    zeroSeedRowBlock 2 896 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_0960 :
    zeroSeedRowBlock 2 960 64 = true := by decide +kernel

private theorem zero_multiplier_00_block_1024 :
    zeroSeedRowBlock 2 1024 32 = true := by decide +kernel

private theorem zero_multiplier_00_tail_end :
    zeroSeedRowTail 2 1056 = true := by decide +kernel

private theorem zero_multiplier_00_checked :
    oneParentPrimeSeedMultiplierCheck 2 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail1024 : zeroSeedRowTail 2 1024 = true :=
    zero_seed_row_tail_of_block (count := 32) zero_multiplier_00_block_1024 zero_multiplier_00_tail_end
  have hTail960 : zeroSeedRowTail 2 960 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0960 hTail1024
  have hTail896 : zeroSeedRowTail 2 896 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0896 hTail960
  have hTail832 : zeroSeedRowTail 2 832 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0832 hTail896
  have hTail768 : zeroSeedRowTail 2 768 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0768 hTail832
  have hTail704 : zeroSeedRowTail 2 704 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0704 hTail768
  have hTail640 : zeroSeedRowTail 2 640 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0640 hTail704
  have hTail576 : zeroSeedRowTail 2 576 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0576 hTail640
  have hTail512 : zeroSeedRowTail 2 512 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0512 hTail576
  have hTail448 : zeroSeedRowTail 2 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 2 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 2 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 2 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 2 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 2 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 2 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_00_block_0000 hTail64

def zeroSeedRowPart00 : List ℕ :=
  [2]

theorem zero_seed_row_part_00_checked :
    zeroSeedRowPart00.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart00, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_00_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
