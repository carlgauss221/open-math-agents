import Erdos1052Z11FarOneSeedShapeThrough1726Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1726

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_20_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[20]! = true := by
  decide +kernel

private theorem parent_block_21_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[21]! = true := by
  decide +kernel

private theorem parent_block_22_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[22]! = true := by
  decide +kernel

private theorem parent_block_23_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[23]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_6 {i : ℕ} (hLo : 20 ≤ i) (hHi : i < 24) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_20_checked
  · exact parent_block_21_checked
  · exact parent_block_22_checked
  · exact parent_block_23_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1726
