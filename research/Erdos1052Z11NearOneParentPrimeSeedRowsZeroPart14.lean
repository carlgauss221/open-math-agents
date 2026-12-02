import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_56_checked :
    oneParentPrimeSeedMultiplierCheck 2575748364309659083434602 = true := by decide +kernel

private theorem zero_multiplier_57_checked :
    oneParentPrimeSeedMultiplierCheck 1019652881511442468377602 = true := by decide +kernel

private theorem zero_multiplier_58_checked :
    oneParentPrimeSeedMultiplierCheck 8928224115418971772418 = true := by decide +kernel

private theorem zero_multiplier_59_checked :
    oneParentPrimeSeedMultiplierCheck 8439961870539964809218 = true := by decide +kernel

private theorem zero_multiplier_60_checked :
    oneParentPrimeSeedMultiplierCheck 708800974804197976322 = true := by decide +kernel

private theorem zero_multiplier_61_checked :
    oneParentPrimeSeedMultiplierCheck 117845041029105098498 = true := by decide +kernel

private theorem zero_multiplier_62_checked :
    oneParentPrimeSeedMultiplierCheck 11244413727915090578 = true := by decide +kernel

private theorem zero_multiplier_63_checked :
    oneParentPrimeSeedMultiplierCheck 9223345639985786882 = true := by decide +kernel

private theorem zero_multiplier_64_block_0000 :
    zeroSeedRowBlock 3895703444972854454 0 64 = true := by decide +kernel

private theorem zero_multiplier_64_block_0064 :
    zeroSeedRowBlock 3895703444972854454 64 5 = true := by decide +kernel

private theorem zero_multiplier_64_tail_end :
    zeroSeedRowTail 3895703444972854454 69 = true := by decide +kernel

private theorem zero_multiplier_64_checked :
    oneParentPrimeSeedMultiplierCheck 3895703444972854454 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail64 : zeroSeedRowTail 3895703444972854454 64 = true :=
    zero_seed_row_tail_of_block (count := 5) zero_multiplier_64_block_0064 zero_multiplier_64_tail_end
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_64_block_0000 hTail64

private theorem zero_multiplier_65_block_0000 :
    zeroSeedRowBlock 115083047937710906 0 64 = true := by decide +kernel

private theorem zero_multiplier_65_block_0064 :
    zeroSeedRowBlock 115083047937710906 64 34 = true := by decide +kernel

private theorem zero_multiplier_65_tail_end :
    zeroSeedRowTail 115083047937710906 98 = true := by decide +kernel

private theorem zero_multiplier_65_checked :
    oneParentPrimeSeedMultiplierCheck 115083047937710906 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail64 : zeroSeedRowTail 115083047937710906 64 = true :=
    zero_seed_row_tail_of_block (count := 34) zero_multiplier_65_block_0064 zero_multiplier_65_tail_end
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_65_block_0000 hTail64

def zeroSeedRowPart14 : List ℕ :=
  [2575748364309659083434602, 1019652881511442468377602, 8928224115418971772418,
  8439961870539964809218, 708800974804197976322, 117845041029105098498,
  11244413727915090578, 9223345639985786882, 3895703444972854454,
  115083047937710906]

theorem zero_seed_row_part_14_checked :
    zeroSeedRowPart14.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart14, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_56_checked, zero_multiplier_57_checked, zero_multiplier_58_checked, zero_multiplier_59_checked, zero_multiplier_60_checked, zero_multiplier_61_checked, zero_multiplier_62_checked, zero_multiplier_63_checked, zero_multiplier_64_checked, zero_multiplier_65_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
