import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_01_checked :
    oneParentPrimeSeedMultiplierCheck 50728546179078946814 = true := by decide +kernel

private theorem zero_multiplier_02_checked :
    oneParentPrimeSeedMultiplierCheck 4359484439294377982 = true := by decide +kernel

private theorem zero_multiplier_03_checked :
    oneParentPrimeSeedMultiplierCheck 1740630866042641406 = true := by decide +kernel

private theorem zero_multiplier_04_block_0000 :
    zeroSeedRowBlock 115083047930683226 0 64 = true := by decide +kernel

private theorem zero_multiplier_04_block_0064 :
    zeroSeedRowBlock 115083047930683226 64 14 = true := by decide +kernel

private theorem zero_multiplier_04_tail_end :
    zeroSeedRowTail 115083047930683226 78 = true := by decide +kernel

private theorem zero_multiplier_04_checked :
    oneParentPrimeSeedMultiplierCheck 115083047930683226 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail64 : zeroSeedRowTail 115083047930683226 64 = true :=
    zero_seed_row_tail_of_block (count := 14) zero_multiplier_04_block_0064 zero_multiplier_04_tail_end
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_04_block_0000 hTail64

private theorem zero_multiplier_05_block_0000 :
    zeroSeedRowBlock 57541523968884734 0 64 = true := by decide +kernel

private theorem zero_multiplier_05_block_0064 :
    zeroSeedRowBlock 57541523968884734 64 64 = true := by decide +kernel

private theorem zero_multiplier_05_block_0128 :
    zeroSeedRowBlock 57541523968884734 128 32 = true := by decide +kernel

private theorem zero_multiplier_05_tail_end :
    zeroSeedRowTail 57541523968884734 160 = true := by decide +kernel

private theorem zero_multiplier_05_checked :
    oneParentPrimeSeedMultiplierCheck 57541523968884734 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail128 : zeroSeedRowTail 57541523968884734 128 = true :=
    zero_seed_row_tail_of_block (count := 32) zero_multiplier_05_block_0128 zero_multiplier_05_tail_end
  have hTail64 : zeroSeedRowTail 57541523968884734 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_05_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_05_block_0000 hTail64

def zeroSeedRowPart01 : List ℕ :=
  [50728546179078946814, 4359484439294377982, 1740630866042641406,
  115083047930683226, 57541523968884734]

theorem zero_seed_row_part_01_checked :
    zeroSeedRowPart01.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart01, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_01_checked, zero_multiplier_02_checked, zero_multiplier_03_checked, zero_multiplier_04_checked, zero_multiplier_05_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
