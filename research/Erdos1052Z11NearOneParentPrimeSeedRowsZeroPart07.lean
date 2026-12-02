import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_12_block_0000 :
    zeroSeedRowBlock 6859484102 0 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0064 :
    zeroSeedRowBlock 6859484102 64 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0128 :
    zeroSeedRowBlock 6859484102 128 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0192 :
    zeroSeedRowBlock 6859484102 192 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0256 :
    zeroSeedRowBlock 6859484102 256 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0320 :
    zeroSeedRowBlock 6859484102 320 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0384 :
    zeroSeedRowBlock 6859484102 384 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0448 :
    zeroSeedRowBlock 6859484102 448 64 = true := by decide +kernel

private theorem zero_multiplier_12_block_0512 :
    zeroSeedRowBlock 6859484102 512 26 = true := by decide +kernel

private theorem zero_multiplier_12_tail_end :
    zeroSeedRowTail 6859484102 538 = true := by decide +kernel

private theorem zero_multiplier_12_checked :
    oneParentPrimeSeedMultiplierCheck 6859484102 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail512 : zeroSeedRowTail 6859484102 512 = true :=
    zero_seed_row_tail_of_block (count := 26) zero_multiplier_12_block_0512 zero_multiplier_12_tail_end
  have hTail448 : zeroSeedRowTail 6859484102 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 6859484102 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 6859484102 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 6859484102 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 6859484102 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 6859484102 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 6859484102 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_12_block_0000 hTail64

def zeroSeedRowPart07 : List ℕ :=
  [6859484102]

theorem zero_seed_row_part_07_checked :
    zeroSeedRowPart07.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart07, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_12_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
