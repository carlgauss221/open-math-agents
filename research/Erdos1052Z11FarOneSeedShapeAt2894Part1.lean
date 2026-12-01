import Erdos1052Z11FarOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_0_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[0]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_1_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[1]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_2_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[2]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_3_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[3]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

theorem far_one_seed_blocks_at_2894_part_1 {i : ℕ}
    (hLo : 0 ≤ i) (hHi : i < 4) :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_0_checked
  · exact far_one_seed_block_1_checked
  · exact far_one_seed_block_2_checked
  · exact far_one_seed_block_3_checked

end OMA.Erdos1052Z11SeedShapesAt2894
