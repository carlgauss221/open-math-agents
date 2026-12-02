import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_16_checked :
    oneParentPrimeSeedMultiplierCheck 8169883083415813602940418 = true := by decide +kernel

private theorem zero_multiplier_17_checked :
    oneParentPrimeSeedMultiplierCheck 686119343000180529381122 = true := by decide +kernel

private theorem zero_multiplier_18_checked :
    oneParentPrimeSeedMultiplierCheck 648597192308462953048322 = true := by decide +kernel

private theorem zero_multiplier_19_checked :
    oneParentPrimeSeedMultiplierCheck 32909782966851204869084522 = true := by decide +kernel

private theorem zero_multiplier_20_checked :
    oneParentPrimeSeedMultiplierCheck 13027885602893395087307522 = true := by decide +kernel

private theorem zero_multiplier_21_checked :
    oneParentPrimeSeedMultiplierCheck 114073999614708245181698 = true := by decide +kernel

private theorem zero_multiplier_22_checked :
    oneParentPrimeSeedMultiplierCheck 107835577906855462346498 = true := by decide +kernel

private theorem zero_multiplier_23_checked :
    oneParentPrimeSeedMultiplierCheck 9056197635886139197442 = true := by decide +kernel

private theorem zero_multiplier_24_checked :
    oneParentPrimeSeedMultiplierCheck 4113722817032145411224066 = true := by decide +kernel

private theorem zero_multiplier_25_checked :
    oneParentPrimeSeedMultiplierCheck 1628485679054446681643066 = true := by decide +kernel

private theorem zero_multiplier_26_checked :
    oneParentPrimeSeedMultiplierCheck 14259249765269446529594 = true := by decide +kernel

private theorem zero_multiplier_27_checked :
    oneParentPrimeSeedMultiplierCheck 13479447061990845223994 = true := by decide +kernel

private theorem zero_multiplier_28_checked :
    oneParentPrimeSeedMultiplierCheck 1132024689674272192826 = true := by decide +kernel

private theorem zero_multiplier_29_checked :
    oneParentPrimeSeedMultiplierCheck 188210091044917778234 = true := by decide +kernel

private theorem zero_multiplier_30_checked :
    oneParentPrimeSeedMultiplierCheck 3140150931627012664451642 = true := by decide +kernel

private theorem zero_multiplier_31_checked :
    oneParentPrimeSeedMultiplierCheck 1243081036245741235754642 = true := by decide +kernel

private theorem zero_multiplier_32_checked :
    oneParentPrimeSeedMultiplierCheck 10884592478940280645778 = true := by decide +kernel

private theorem zero_multiplier_33_checked :
    oneParentPrimeSeedMultiplierCheck 10289341341686414418578 = true := by decide +kernel

private theorem zero_multiplier_34_checked :
    oneParentPrimeSeedMultiplierCheck 864114706316069327762 = true := by decide +kernel

private theorem zero_multiplier_35_checked :
    oneParentPrimeSeedMultiplierCheck 143667456224648493458 = true := by decide +kernel

private theorem zero_multiplier_36_block_0000 :
    zeroSeedRowBlock 17958431793111604874 0 64 = true := by decide +kernel

private theorem zero_multiplier_36_block_0064 :
    zeroSeedRowBlock 17958431793111604874 64 2 = true := by decide +kernel

private theorem zero_multiplier_36_tail_end :
    zeroSeedRowTail 17958431793111604874 66 = true := by decide +kernel

private theorem zero_multiplier_36_checked :
    oneParentPrimeSeedMultiplierCheck 17958431793111604874 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail64 : zeroSeedRowTail 17958431793111604874 64 = true :=
    zero_seed_row_tail_of_block (count := 2) zero_multiplier_36_block_0064 zero_multiplier_36_tail_end
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_36_block_0000 hTail64

private theorem zero_multiplier_37_checked :
    oneParentPrimeSeedMultiplierCheck 2575740995034473949256298 = true := by decide +kernel

private theorem zero_multiplier_38_checked :
    oneParentPrimeSeedMultiplierCheck 1019649964261146868663298 = true := by decide +kernel

private theorem zero_multiplier_39_checked :
    oneParentPrimeSeedMultiplierCheck 8928198571564869895682 = true := by decide +kernel

private theorem zero_multiplier_40_checked :
    oneParentPrimeSeedMultiplierCheck 8439937723615351418882 = true := by decide +kernel

private theorem zero_multiplier_41_checked :
    oneParentPrimeSeedMultiplierCheck 708798946908341688578 = true := by decide +kernel

private theorem zero_multiplier_42_checked :
    oneParentPrimeSeedMultiplierCheck 117844703871738105602 = true := by decide +kernel

private theorem zero_multiplier_43_checked :
    oneParentPrimeSeedMultiplierCheck 14730587791231157306 = true := by decide +kernel

private theorem zero_multiplier_44_checked :
    oneParentPrimeSeedMultiplierCheck 11244381557389349522 = true := by decide +kernel

private theorem zero_multiplier_45_checked :
    oneParentPrimeSeedMultiplierCheck 1087926600539830901465006 = true := by decide +kernel

private theorem zero_multiplier_46_checked :
    oneParentPrimeSeedMultiplierCheck 430673861035605622094006 = true := by decide +kernel

private theorem zero_multiplier_47_checked :
    oneParentPrimeSeedMultiplierCheck 3771040931379492368054 = true := by decide +kernel

private theorem zero_multiplier_48_checked :
    oneParentPrimeSeedMultiplierCheck 3564812135273653558454 = true := by decide +kernel

private theorem zero_multiplier_49_checked :
    oneParentPrimeSeedMultiplierCheck 299378404219514122166 = true := by decide +kernel

def zeroSeedRowPart11 : List ℕ :=
  [8169883083415813602940418, 686119343000180529381122, 648597192308462953048322,
  32909782966851204869084522, 13027885602893395087307522, 114073999614708245181698,
  107835577906855462346498, 9056197635886139197442, 4113722817032145411224066,
  1628485679054446681643066, 14259249765269446529594, 13479447061990845223994,
  1132024689674272192826, 188210091044917778234, 3140150931627012664451642,
  1243081036245741235754642, 10884592478940280645778, 10289341341686414418578,
  864114706316069327762, 143667456224648493458, 17958431793111604874,
  2575740995034473949256298, 1019649964261146868663298, 8928198571564869895682,
  8439937723615351418882, 708798946908341688578, 117844703871738105602,
  14730587791231157306, 11244381557389349522, 1087926600539830901465006,
  430673861035605622094006, 3771040931379492368054, 3564812135273653558454,
  299378404219514122166]

theorem zero_seed_row_part_11_checked :
    zeroSeedRowPart11.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart11, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_16_checked, zero_multiplier_17_checked, zero_multiplier_18_checked, zero_multiplier_19_checked, zero_multiplier_20_checked, zero_multiplier_21_checked, zero_multiplier_22_checked, zero_multiplier_23_checked, zero_multiplier_24_checked, zero_multiplier_25_checked, zero_multiplier_26_checked, zero_multiplier_27_checked, zero_multiplier_28_checked, zero_multiplier_29_checked, zero_multiplier_30_checked, zero_multiplier_31_checked, zero_multiplier_32_checked, zero_multiplier_33_checked, zero_multiplier_34_checked, zero_multiplier_35_checked, zero_multiplier_36_checked, zero_multiplier_37_checked, zero_multiplier_38_checked, zero_multiplier_39_checked, zero_multiplier_40_checked, zero_multiplier_41_checked, zero_multiplier_42_checked, zero_multiplier_43_checked, zero_multiplier_44_checked, zero_multiplier_45_checked, zero_multiplier_46_checked, zero_multiplier_47_checked, zero_multiplier_48_checked, zero_multiplier_49_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
