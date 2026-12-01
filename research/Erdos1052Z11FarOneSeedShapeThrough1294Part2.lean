import Erdos1052Z11FarOneSeedShapeThrough1294Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1294

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_4_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[4]! = true := by
  decide +kernel

private theorem parent_block_5_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[5]! = true := by
  decide +kernel

private theorem parent_block_6_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[6]! = true := by
  decide +kernel

private theorem parent_block_7_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[7]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_2 {i : ℕ} (hLo : 4 ≤ i) (hHi : i < 8) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_4_checked
  · exact parent_block_5_checked
  · exact parent_block_6_checked
  · exact parent_block_7_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1294
