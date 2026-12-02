import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_14_block_0000 :
    zeroSeedRowBlock 4294955006 0 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0064 :
    zeroSeedRowBlock 4294955006 64 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0128 :
    zeroSeedRowBlock 4294955006 128 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0192 :
    zeroSeedRowBlock 4294955006 192 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0256 :
    zeroSeedRowBlock 4294955006 256 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0320 :
    zeroSeedRowBlock 4294955006 320 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0384 :
    zeroSeedRowBlock 4294955006 384 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0448 :
    zeroSeedRowBlock 4294955006 448 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0512 :
    zeroSeedRowBlock 4294955006 512 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0576 :
    zeroSeedRowBlock 4294955006 576 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0640 :
    zeroSeedRowBlock 4294955006 640 64 = true := by decide +kernel

private theorem zero_multiplier_14_block_0704 :
    zeroSeedRowBlock 4294955006 704 43 = true := by decide +kernel

private theorem zero_multiplier_14_tail_end :
    zeroSeedRowTail 4294955006 747 = true := by decide +kernel

private theorem zero_multiplier_14_checked :
    oneParentPrimeSeedMultiplierCheck 4294955006 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail704 : zeroSeedRowTail 4294955006 704 = true :=
    zero_seed_row_tail_of_block (count := 43) zero_multiplier_14_block_0704 zero_multiplier_14_tail_end
  have hTail640 : zeroSeedRowTail 4294955006 640 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0640 hTail704
  have hTail576 : zeroSeedRowTail 4294955006 576 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0576 hTail640
  have hTail512 : zeroSeedRowTail 4294955006 512 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0512 hTail576
  have hTail448 : zeroSeedRowTail 4294955006 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 4294955006 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 4294955006 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 4294955006 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 4294955006 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 4294955006 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 4294955006 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_14_block_0000 hTail64

def zeroSeedRowPart09 : List ℕ :=
  [4294955006]

theorem zero_seed_row_part_09_checked :
    zeroSeedRowPart09.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart09, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_14_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
