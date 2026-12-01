import Erdos1052Z11FarOneElevenSeedShapeAt2918Base

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_0_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[0]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_1_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[1]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_2_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[2]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_3_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[3]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

theorem far_one_seed_blocks_at_2918_part_1 {i : ℕ}
    (hLo : 0 ≤ i) (hHi : i < 4) :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_0_checked
  · exact far_one_seed_block_1_checked
  · exact far_one_seed_block_2_checked
  · exact far_one_seed_block_3_checked

private theorem far_one_seed_block_4_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[4]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_5_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[5]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_6_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[6]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_7_checked :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[7]! = true :=
  far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_at_2918 (n := 8) (by decide +kernel) (by decide +kernel))

theorem far_one_seed_blocks_at_2918_part_2 {i : ℕ}
    (hLo : 4 ≤ i) (hHi : i < 8) :
    farOneSeedParentBlockCheckAt2918 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_4_checked
  · exact far_one_seed_block_5_checked
  · exact far_one_seed_block_6_checked
  · exact far_one_seed_block_7_checked

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
