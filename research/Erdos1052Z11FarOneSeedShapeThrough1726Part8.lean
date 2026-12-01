import Erdos1052Z11FarOneSeedShapeThrough1726Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1726

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_28_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[28]! = true := by
  decide +kernel

private theorem parent_block_29_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[29]! = true := by
  decide +kernel

private theorem parent_block_30_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[30]! = true := by
  decide +kernel

private theorem parent_block_31_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[31]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_8 {i : ℕ} (hLo : 28 ≤ i) (hHi : i < 32) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_28_checked
  · exact parent_block_29_checked
  · exact parent_block_30_checked
  · exact parent_block_31_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1726
