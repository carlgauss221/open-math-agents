import Erdos1052Z11FarOneSeedShapeThrough1294Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1294

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_24_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[24]! = true := by
  decide +kernel

private theorem parent_block_25_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[25]! = true := by
  decide +kernel

private theorem parent_block_26_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[26]! = true := by
  decide +kernel

private theorem parent_block_27_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[27]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_7 {i : ℕ} (hLo : 24 ≤ i) (hHi : i < 28) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_24_checked
  · exact parent_block_25_checked
  · exact parent_block_26_checked
  · exact parent_block_27_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1294
