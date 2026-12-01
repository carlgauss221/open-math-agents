import Erdos1052Z11FarOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_24_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[24]! = true :=
  by decide +kernel

private theorem far_one_seed_block_25_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[25]! = true :=
  by decide +kernel

private theorem far_one_seed_block_26_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[26]! = true :=
  by decide +kernel

private theorem far_one_seed_block_27_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[27]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_at_2894_part_7 {i : ℕ}
    (hLo : 24 ≤ i) (hHi : i < 28) :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_24_checked
  · exact far_one_seed_block_25_checked
  · exact far_one_seed_block_26_checked
  · exact far_one_seed_block_27_checked

end OMA.Erdos1052Z11SeedShapesAt2894
