import Erdos1052Z11FarOneElevenSeedShapeBelow3242Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3242

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_24_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[24]! = true :=
  by decide +kernel

private theorem far_one_seed_block_25_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[25]! = true :=
  by decide +kernel

private theorem far_one_seed_block_26_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[26]! = true :=
  by decide +kernel

private theorem far_one_seed_block_27_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[27]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_below_3242_part_7 {i : ℕ}
    (hLo : 24 ≤ i) (hHi : i < 28) :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_24_checked
  · exact far_one_seed_block_25_checked
  · exact far_one_seed_block_26_checked
  · exact far_one_seed_block_27_checked

private theorem far_one_seed_block_28_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[28]! = true :=
  by decide +kernel

private theorem far_one_seed_block_29_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[29]! = true :=
  by decide +kernel

private theorem far_one_seed_block_30_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[30]! = true :=
  by decide +kernel

private theorem far_one_seed_block_31_checked :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[31]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_below_3242_part_8 {i : ℕ}
    (hLo : 28 ≤ i) (hHi : i < 32) :
    farOneSeedParentBlockCheckBelow3242 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_28_checked
  · exact far_one_seed_block_29_checked
  · exact far_one_seed_block_30_checked
  · exact far_one_seed_block_31_checked

end OMA.Erdos1052Z11ElevenSeedShapesBelow3242
