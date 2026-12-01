import Erdos1052Z11FarOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_28_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[28]! = true :=
  by decide +kernel

private theorem far_one_seed_block_29_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[29]! = true :=
  by decide +kernel

private theorem far_one_seed_block_30_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[30]! = true :=
  by decide +kernel

private theorem far_one_seed_block_31_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[31]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_at_2894_part_8 {i : ℕ}
    (hLo : 28 ≤ i) (hHi : i < 32) :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_28_checked
  · exact far_one_seed_block_29_checked
  · exact far_one_seed_block_30_checked
  · exact far_one_seed_block_31_checked

end OMA.Erdos1052Z11SeedShapesAt2894
