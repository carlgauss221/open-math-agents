import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_06_block_0000 :
    zeroSeedRowBlock 1199426299663766 0 64 = true := by decide +kernel

private theorem zero_multiplier_06_block_0064 :
    zeroSeedRowBlock 1199426299663766 64 64 = true := by decide +kernel

private theorem zero_multiplier_06_block_0128 :
    zeroSeedRowBlock 1199426299663766 128 34 = true := by decide +kernel

private theorem zero_multiplier_06_tail_end :
    zeroSeedRowTail 1199426299663766 162 = true := by decide +kernel

private theorem zero_multiplier_06_checked :
    oneParentPrimeSeedMultiplierCheck 1199426299663766 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail128 : zeroSeedRowTail 1199426299663766 128 = true :=
    zero_seed_row_tail_of_block (count := 34) zero_multiplier_06_block_0128 zero_multiplier_06_tail_end
  have hTail64 : zeroSeedRowTail 1199426299663766 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_06_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_06_block_0000 hTail64

private theorem zero_multiplier_07_block_0000 :
    zeroSeedRowBlock 474812873632766 0 64 = true := by decide +kernel

private theorem zero_multiplier_07_block_0064 :
    zeroSeedRowBlock 474812873632766 64 64 = true := by decide +kernel

private theorem zero_multiplier_07_block_0128 :
    zeroSeedRowBlock 474812873632766 128 25 = true := by decide +kernel

private theorem zero_multiplier_07_tail_end :
    zeroSeedRowTail 474812873632766 153 = true := by decide +kernel

private theorem zero_multiplier_07_checked :
    oneParentPrimeSeedMultiplierCheck 474812873632766 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail128 : zeroSeedRowTail 474812873632766 128 = true :=
    zero_seed_row_tail_of_block (count := 25) zero_multiplier_07_block_0128 zero_multiplier_07_tail_end
  have hTail64 : zeroSeedRowTail 474812873632766 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_07_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_07_block_0000 hTail64

def zeroSeedRowPart02 : List ℕ :=
  [1199426299663766, 474812873632766]

theorem zero_seed_row_part_02_checked :
    zeroSeedRowPart02.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart02, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_06_checked, zero_multiplier_07_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
