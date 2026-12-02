import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_10_block_0000 :
    zeroSeedRowBlock 330061174526 0 64 = true := by decide +kernel

private theorem zero_multiplier_10_block_0064 :
    zeroSeedRowBlock 330061174526 64 64 = true := by decide +kernel

private theorem zero_multiplier_10_block_0128 :
    zeroSeedRowBlock 330061174526 128 64 = true := by decide +kernel

private theorem zero_multiplier_10_block_0192 :
    zeroSeedRowBlock 330061174526 192 64 = true := by decide +kernel

private theorem zero_multiplier_10_block_0256 :
    zeroSeedRowBlock 330061174526 256 64 = true := by decide +kernel

private theorem zero_multiplier_10_block_0320 :
    zeroSeedRowBlock 330061174526 320 64 = true := by decide +kernel

private theorem zero_multiplier_10_block_0384 :
    zeroSeedRowBlock 330061174526 384 64 = true := by decide +kernel

private theorem zero_multiplier_10_block_0448 :
    zeroSeedRowBlock 330061174526 448 33 = true := by decide +kernel

private theorem zero_multiplier_10_tail_end :
    zeroSeedRowTail 330061174526 481 = true := by decide +kernel

private theorem zero_multiplier_10_checked :
    oneParentPrimeSeedMultiplierCheck 330061174526 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail448 : zeroSeedRowTail 330061174526 448 = true :=
    zero_seed_row_tail_of_block (count := 33) zero_multiplier_10_block_0448 zero_multiplier_10_tail_end
  have hTail384 : zeroSeedRowTail 330061174526 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_10_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 330061174526 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_10_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 330061174526 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_10_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 330061174526 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_10_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 330061174526 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_10_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 330061174526 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_10_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_10_block_0000 hTail64

def zeroSeedRowPart05 : List ℕ :=
  [330061174526]

theorem zero_seed_row_part_05_checked :
    zeroSeedRowPart05.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart05, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_10_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
