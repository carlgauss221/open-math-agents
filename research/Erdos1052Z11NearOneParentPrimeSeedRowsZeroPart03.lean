import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_08_block_0000 :
    zeroSeedRowBlock 4157528336894 0 64 = true := by decide +kernel

private theorem zero_multiplier_08_block_0064 :
    zeroSeedRowBlock 4157528336894 64 64 = true := by decide +kernel

private theorem zero_multiplier_08_block_0128 :
    zeroSeedRowBlock 4157528336894 128 64 = true := by decide +kernel

private theorem zero_multiplier_08_block_0192 :
    zeroSeedRowBlock 4157528336894 192 64 = true := by decide +kernel

private theorem zero_multiplier_08_block_0256 :
    zeroSeedRowBlock 4157528336894 256 64 = true := by decide +kernel

private theorem zero_multiplier_08_block_0320 :
    zeroSeedRowBlock 4157528336894 320 64 = true := by decide +kernel

private theorem zero_multiplier_08_block_0384 :
    zeroSeedRowBlock 4157528336894 384 38 = true := by decide +kernel

private theorem zero_multiplier_08_tail_end :
    zeroSeedRowTail 4157528336894 422 = true := by decide +kernel

private theorem zero_multiplier_08_checked :
    oneParentPrimeSeedMultiplierCheck 4157528336894 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail384 : zeroSeedRowTail 4157528336894 384 = true :=
    zero_seed_row_tail_of_block (count := 38) zero_multiplier_08_block_0384 zero_multiplier_08_tail_end
  have hTail320 : zeroSeedRowTail 4157528336894 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_08_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 4157528336894 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_08_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 4157528336894 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_08_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 4157528336894 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_08_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 4157528336894 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_08_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_08_block_0000 hTail64

def zeroSeedRowPart03 : List ℕ :=
  [4157528336894]

theorem zero_seed_row_part_03_checked :
    zeroSeedRowPart03.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart03, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_08_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
