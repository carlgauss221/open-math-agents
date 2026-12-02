import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_50_checked :
    oneParentPrimeSeedMultiplierCheck 49774565191903994294 = true := by decide +kernel

private theorem zero_multiplier_51_checked :
    oneParentPrimeSeedMultiplierCheck 6221820567581236382 = true := by decide +kernel

private theorem zero_multiplier_52_block_0000 :
    zeroSeedRowBlock 4749336919545218534 0 64 = true := by decide +kernel

private theorem zero_multiplier_52_block_0064 :
    zeroSeedRowBlock 4749336919545218534 64 3 = true := by decide +kernel

private theorem zero_multiplier_52_tail_end :
    zeroSeedRowTail 4749336919545218534 67 = true := by decide +kernel

private theorem zero_multiplier_52_checked :
    oneParentPrimeSeedMultiplierCheck 4749336919545218534 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail64 : zeroSeedRowTail 4749336919545218534 64 = true :=
    zero_seed_row_tail_of_block (count := 3) zero_multiplier_52_block_0064 zero_multiplier_52_tail_end
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_52_block_0000 hTail64

private theorem zero_multiplier_53_checked :
    oneParentPrimeSeedMultiplierCheck 3895692299275889846 = true := by decide +kernel

private theorem zero_multiplier_54_checked :
    oneParentPrimeSeedMultiplierCheck 81018464685185302526 = true := by decide +kernel

def zeroSeedRowPart12 : List ℕ :=
  [49774565191903994294, 6221820567581236382, 4749336919545218534,
  3895692299275889846, 81018464685185302526]

theorem zero_seed_row_part_12_checked :
    zeroSeedRowPart12.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart12, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_50_checked, zero_multiplier_51_checked, zero_multiplier_52_checked, zero_multiplier_53_checked, zero_multiplier_54_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
