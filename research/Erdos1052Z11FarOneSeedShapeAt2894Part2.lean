import Erdos1052Z11FarOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_4_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[4]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_5_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[5]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_6_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[6]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_7_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[7]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

theorem far_one_seed_blocks_at_2894_part_2 {i : ℕ}
    (hLo : 4 ≤ i) (hHi : i < 8) :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_4_checked
  · exact far_one_seed_block_5_checked
  · exact far_one_seed_block_6_checked
  · exact far_one_seed_block_7_checked

end OMA.Erdos1052Z11SeedShapesAt2894
