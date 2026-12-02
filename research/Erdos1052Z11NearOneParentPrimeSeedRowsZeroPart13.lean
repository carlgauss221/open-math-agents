import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_55_block_0000 :
    zeroSeedRowBlock 4294967294 0 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0064 :
    zeroSeedRowBlock 4294967294 64 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0128 :
    zeroSeedRowBlock 4294967294 128 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0192 :
    zeroSeedRowBlock 4294967294 192 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0256 :
    zeroSeedRowBlock 4294967294 256 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0320 :
    zeroSeedRowBlock 4294967294 320 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0384 :
    zeroSeedRowBlock 4294967294 384 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0448 :
    zeroSeedRowBlock 4294967294 448 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0512 :
    zeroSeedRowBlock 4294967294 512 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0576 :
    zeroSeedRowBlock 4294967294 576 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0640 :
    zeroSeedRowBlock 4294967294 640 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0704 :
    zeroSeedRowBlock 4294967294 704 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0768 :
    zeroSeedRowBlock 4294967294 768 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0832 :
    zeroSeedRowBlock 4294967294 832 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0896 :
    zeroSeedRowBlock 4294967294 896 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_0960 :
    zeroSeedRowBlock 4294967294 960 64 = true := by decide +kernel

private theorem zero_multiplier_55_block_1024 :
    zeroSeedRowBlock 4294967294 1024 2 = true := by decide +kernel

private theorem zero_multiplier_55_tail_end :
    zeroSeedRowTail 4294967294 1026 = true := by decide +kernel

private theorem zero_multiplier_55_checked :
    oneParentPrimeSeedMultiplierCheck 4294967294 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail1024 : zeroSeedRowTail 4294967294 1024 = true :=
    zero_seed_row_tail_of_block (count := 2) zero_multiplier_55_block_1024 zero_multiplier_55_tail_end
  have hTail960 : zeroSeedRowTail 4294967294 960 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0960 hTail1024
  have hTail896 : zeroSeedRowTail 4294967294 896 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0896 hTail960
  have hTail832 : zeroSeedRowTail 4294967294 832 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0832 hTail896
  have hTail768 : zeroSeedRowTail 4294967294 768 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0768 hTail832
  have hTail704 : zeroSeedRowTail 4294967294 704 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0704 hTail768
  have hTail640 : zeroSeedRowTail 4294967294 640 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0640 hTail704
  have hTail576 : zeroSeedRowTail 4294967294 576 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0576 hTail640
  have hTail512 : zeroSeedRowTail 4294967294 512 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0512 hTail576
  have hTail448 : zeroSeedRowTail 4294967294 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 4294967294 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 4294967294 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 4294967294 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 4294967294 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 4294967294 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 4294967294 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_55_block_0000 hTail64

def zeroSeedRowPart13 : List ℕ :=
  [4294967294]

theorem zero_seed_row_part_13_checked :
    zeroSeedRowPart13.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart13, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_55_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
