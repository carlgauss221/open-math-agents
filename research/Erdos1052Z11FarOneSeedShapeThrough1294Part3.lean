import Erdos1052Z11FarOneSeedShapeThrough1294Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1294

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_8_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[8]! = true := by
  decide +kernel

private theorem parent_block_9_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[9]! = true := by
  decide +kernel

private theorem parent_block_10_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[10]! = true := by
  decide +kernel

private theorem parent_block_11_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[11]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_3 {i : ℕ} (hLo : 8 ≤ i) (hHi : i < 12) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_8_checked
  · exact parent_block_9_checked
  · exact parent_block_10_checked
  · exact parent_block_11_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1294
