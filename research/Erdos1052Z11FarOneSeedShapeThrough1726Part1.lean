import Erdos1052Z11FarOneSeedShapeThrough1726Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1726

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_0_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[0]! = true := by
  decide +kernel

private theorem parent_block_1_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[1]! = true := by
  decide +kernel

private theorem parent_block_2_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[2]! = true := by
  decide +kernel

private theorem parent_block_3_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[3]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_1 {i : ℕ} (hLo : 0 ≤ i) (hHi : i < 4) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_0_checked
  · exact parent_block_1_checked
  · exact parent_block_2_checked
  · exact parent_block_3_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1726
