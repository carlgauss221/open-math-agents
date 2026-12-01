import Erdos1052Z11FarOneElevenSeedShapeAt2918Base

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_16_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[16]! = true :=
  by decide +kernel

private theorem far_one_seed_block_17_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[17]! = true :=
  by decide +kernel

private theorem far_one_seed_block_18_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[18]! = true :=
  by decide +kernel

private theorem far_one_seed_block_19_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[19]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_at_2918_part_5 {i : ℕ}
    (hLo : 16 ≤ i) (hHi : i < 20) :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_16_checked
  · exact far_one_seed_block_17_checked
  · exact far_one_seed_block_18_checked
  · exact far_one_seed_block_19_checked

private theorem far_one_seed_block_20_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[20]! = true :=
  by decide +kernel

private theorem far_one_seed_block_21_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[21]! = true :=
  by decide +kernel

private theorem far_one_seed_block_22_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[22]! = true :=
  by decide +kernel

private theorem far_one_seed_block_23_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[23]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_at_2918_part_6 {i : ℕ}
    (hLo : 20 ≤ i) (hHi : i < 24) :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_20_checked
  · exact far_one_seed_block_21_checked
  · exact far_one_seed_block_22_checked
  · exact far_one_seed_block_23_checked

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
