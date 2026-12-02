import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_67_checked :
    oneParentPrimeSeedMultiplierCheck 19479097012963031910017642 = true := by decide +kernel

private theorem zero_multiplier_68_checked :
    oneParentPrimeSeedMultiplierCheck 7711124919546243150320642 = true := by decide +kernel

private theorem zero_multiplier_69_checked :
    oneParentPrimeSeedMultiplierCheck 67519694900139753739778 = true := by decide +kernel

private theorem zero_multiplier_70_checked :
    oneParentPrimeSeedMultiplierCheck 5360307374122773653762 = true := by decide +kernel

private theorem zero_multiplier_71_checked :
    oneParentPrimeSeedMultiplierCheck 891203123142730227458 = true := by decide +kernel

private theorem zero_multiplier_72_checked :
    oneParentPrimeSeedMultiplierCheck 111400388935270306874 = true := by decide +kernel

private theorem zero_multiplier_73_checked :
    oneParentPrimeSeedMultiplierCheck 85035878851719701138 = true := by decide +kernel

private theorem zero_multiplier_74_checked :
    oneParentPrimeSeedMultiplierCheck 69751551430578155522 = true := by decide +kernel

private theorem zero_multiplier_75_checked :
    oneParentPrimeSeedMultiplierCheck 29461257314512100534 = true := by decide +kernel

private theorem zero_multiplier_76_checked :
    oneParentPrimeSeedMultiplierCheck 69751750991938584578 = true := by decide +kernel

def zeroSeedRowPart16 : List ℕ :=
  [19479097012963031910017642, 7711124919546243150320642, 67519694900139753739778,
  5360307374122773653762, 891203123142730227458, 111400388935270306874,
  85035878851719701138, 69751551430578155522, 29461257314512100534,
  69751750991938584578]

theorem zero_seed_row_part_16_checked :
    zeroSeedRowPart16.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart16, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_67_checked, zero_multiplier_68_checked, zero_multiplier_69_checked, zero_multiplier_70_checked, zero_multiplier_71_checked, zero_multiplier_72_checked, zero_multiplier_73_checked, zero_multiplier_74_checked, zero_multiplier_75_checked, zero_multiplier_76_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
