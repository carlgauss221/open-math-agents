import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_09_block_0000 :
    zeroSeedRowBlock 3930163511294 0 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0064 :
    zeroSeedRowBlock 3930163511294 64 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0128 :
    zeroSeedRowBlock 3930163511294 128 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0192 :
    zeroSeedRowBlock 3930163511294 192 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0256 :
    zeroSeedRowBlock 3930163511294 256 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0320 :
    zeroSeedRowBlock 3930163511294 320 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0384 :
    zeroSeedRowBlock 3930163511294 384 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0448 :
    zeroSeedRowBlock 3930163511294 448 64 = true := by decide +kernel

private theorem zero_multiplier_09_block_0512 :
    zeroSeedRowBlock 3930163511294 512 51 = true := by decide +kernel

private theorem zero_multiplier_09_tail_end :
    zeroSeedRowTail 3930163511294 563 = true := by decide +kernel

private theorem zero_multiplier_09_checked :
    oneParentPrimeSeedMultiplierCheck 3930163511294 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail512 : zeroSeedRowTail 3930163511294 512 = true :=
    zero_seed_row_tail_of_block (count := 51) zero_multiplier_09_block_0512 zero_multiplier_09_tail_end
  have hTail448 : zeroSeedRowTail 3930163511294 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 3930163511294 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 3930163511294 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 3930163511294 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 3930163511294 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 3930163511294 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 3930163511294 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_09_block_0000 hTail64

def zeroSeedRowPart04 : List ℕ :=
  [3930163511294]

theorem zero_seed_row_part_04_checked :
    zeroSeedRowPart04.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart04, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_09_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
