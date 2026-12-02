import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_15_block_0000 :
    zeroSeedRowBlock 1814078282 0 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0064 :
    zeroSeedRowBlock 1814078282 64 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0128 :
    zeroSeedRowBlock 1814078282 128 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0192 :
    zeroSeedRowBlock 1814078282 192 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0256 :
    zeroSeedRowBlock 1814078282 256 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0320 :
    zeroSeedRowBlock 1814078282 320 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0384 :
    zeroSeedRowBlock 1814078282 384 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0448 :
    zeroSeedRowBlock 1814078282 448 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0512 :
    zeroSeedRowBlock 1814078282 512 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0576 :
    zeroSeedRowBlock 1814078282 576 64 = true := by decide +kernel

private theorem zero_multiplier_15_block_0640 :
    zeroSeedRowBlock 1814078282 640 1 = true := by decide +kernel

private theorem zero_multiplier_15_tail_end :
    zeroSeedRowTail 1814078282 641 = true := by decide +kernel

private theorem zero_multiplier_15_checked :
    oneParentPrimeSeedMultiplierCheck 1814078282 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail640 : zeroSeedRowTail 1814078282 640 = true :=
    zero_seed_row_tail_of_block (count := 1) zero_multiplier_15_block_0640 zero_multiplier_15_tail_end
  have hTail576 : zeroSeedRowTail 1814078282 576 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0576 hTail640
  have hTail512 : zeroSeedRowTail 1814078282 512 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0512 hTail576
  have hTail448 : zeroSeedRowTail 1814078282 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 1814078282 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 1814078282 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 1814078282 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 1814078282 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 1814078282 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 1814078282 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_15_block_0000 hTail64

def zeroSeedRowPart10 : List ℕ :=
  [1814078282]

theorem zero_seed_row_part_10_checked :
    zeroSeedRowPart10.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart10, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_15_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
