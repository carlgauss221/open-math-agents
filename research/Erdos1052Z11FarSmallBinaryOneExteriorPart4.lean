import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5500

private theorem parent_block_24_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[24]! = true := by
  decide +kernel

private theorem parent_block_25_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[25]! = true := by
  decide +kernel

private theorem parent_block_26_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[26]! = true := by
  decide +kernel

private theorem parent_block_27_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[27]! = true := by
  decide +kernel

private theorem parent_block_28_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[28]! = true := by
  decide +kernel

private theorem parent_block_29_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[29]! = true := by
  decide +kernel

private theorem parent_block_30_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[30]! = true := by
  decide +kernel

private theorem parent_block_31_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[31]! = true := by
  decide +kernel

theorem one_exterior_blocks_4 {i : ℕ} (hLo : 24 ≤ i) (hHi : i < 32) :
    oneExteriorParentsCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_24_checked
  · exact parent_block_25_checked
  · exact parent_block_26_checked
  · exact parent_block_27_checked
  · exact parent_block_28_checked
  · exact parent_block_29_checked
  · exact parent_block_30_checked
  · exact parent_block_31_checked

end OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
