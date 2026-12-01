import Erdos1052Z11FarOneElevenSeedShapeBelow3166Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3166

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem far_one_seed_block_8_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[8]! = true :=
  far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_9_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[9]! = true :=
  far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_10_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[10]! = true :=
  far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel) (by decide +kernel))

private theorem far_one_seed_block_11_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[11]! = true :=
  far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel)
    (far_one_seed_parent_take_drop_below_3166 (n := 8) (by decide +kernel) (by decide +kernel))

theorem far_one_seed_blocks_below_3166_part_3 {i : ℕ}
    (hLo : 8 ≤ i) (hHi : i < 12) :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_8_checked
  · exact far_one_seed_block_9_checked
  · exact far_one_seed_block_10_checked
  · exact far_one_seed_block_11_checked

private theorem far_one_seed_block_12_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[12]! = true :=
  by decide +kernel

private theorem far_one_seed_block_13_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[13]! = true :=
  by decide +kernel

private theorem far_one_seed_block_14_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[14]! = true :=
  by decide +kernel

private theorem far_one_seed_block_15_checked :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[15]! = true :=
  by decide +kernel

theorem far_one_seed_blocks_below_3166_part_4 {i : ℕ}
    (hLo : 12 ≤ i) (hHi : i < 16) :
    farOneSeedParentBlockCheckBelow3166 oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact far_one_seed_block_12_checked
  · exact far_one_seed_block_13_checked
  · exact far_one_seed_block_14_checked
  · exact far_one_seed_block_15_checked

end OMA.Erdos1052Z11ElevenSeedShapesBelow3166
