import Erdos1052Z11FarOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_16_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[16]! = true :=
  by decide +kernel

private theorem far_one_seed_block_17_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[17]! = true :=
  by decide +kernel

private theorem far_one_seed_block_18_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[18]! = true :=
  by decide +kernel

private theorem far_one_seed_block_19_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[19]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_at_2894_part_5 {i : ℕ}
    (hLo : 16 ≤ i) (hHi : i < 20) :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_16_checked
  · exact far_one_seed_block_17_checked
  · exact far_one_seed_block_18_checked
  · exact far_one_seed_block_19_checked

end OMA.Erdos1052Z11SeedShapesAt2894
