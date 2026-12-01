import Erdos1052Z11FarOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_8_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[8]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_9_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[9]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_10_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[10]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_11_checked :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[11]! = true :=
  far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2894 (n := 8) (by decide +kernel) (by decide +kernel))

theorem far_one_seed_blocks_at_2894_part_3 {i : ℕ}
    (hLo : 8 ≤ i) (hHi : i < 12) :
    farOneSeedParentBlockCheckAt2894 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_8_checked
  · exact far_one_seed_block_9_checked
  · exact far_one_seed_block_10_checked
  · exact far_one_seed_block_11_checked

end OMA.Erdos1052Z11SeedShapesAt2894
