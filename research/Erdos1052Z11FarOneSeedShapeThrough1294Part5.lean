import Erdos1052Z11FarOneSeedShapeThrough1294Rows

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1294

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

set_option maxRecDepth 24000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 10000

private theorem parent_block_16_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[16]! = true := by
  decide +kernel

private theorem parent_block_17_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[17]! = true := by
  decide +kernel

private theorem parent_block_18_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[18]! = true := by
  decide +kernel

private theorem parent_block_19_checked :
    oneSeedParentBlockCheck oneExteriorParentBlocks[19]! = true := by
  decide +kernel

theorem one_seed_parent_blocks_5 {i : ℕ} (hLo : 16 ≤ i) (hHi : i < 20) :
    oneSeedParentBlockCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_16_checked
  · exact parent_block_17_checked
  · exact parent_block_18_checked
  · exact parent_block_19_checked

end OMA.Erdos1052Z11FarOneSeedShapeThrough1294
