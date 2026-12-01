import Erdos1052Z11FarOneSeedShapeThrough1294Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1294

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_12_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[12]! = true := by
  decide +kernel

private theorem parent_block_13_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[13]! = true := by
  decide +kernel

private theorem parent_block_14_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[14]! = true := by
  decide +kernel

private theorem parent_block_15_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[15]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_4 {i : ℕ} (hLo : 12 ≤ i) (hHi : i < 16) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_12_checked
  · exact parent_block_13_checked
  · exact parent_block_14_checked
  · exact parent_block_15_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1294
