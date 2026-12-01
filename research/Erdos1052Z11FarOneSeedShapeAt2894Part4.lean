import Erdos1052Z11FarOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_12_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[12]! = true :=
  by decide +kernel

private theorem far_one_seed_block_13_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[13]! = true :=
  by decide +kernel

private theorem far_one_seed_block_14_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[14]! = true :=
  by decide +kernel

private theorem far_one_seed_block_15_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[15]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_at_2894_part_4 {i : ℕ}
    (hLo : 12 ≤ i) (hHi : i < 16) :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_12_checked
  · exact far_one_seed_block_13_checked
  · exact far_one_seed_block_14_checked
  · exact far_one_seed_block_15_checked

end OMA.Erdos1052Z11SeedShapesAt2894
