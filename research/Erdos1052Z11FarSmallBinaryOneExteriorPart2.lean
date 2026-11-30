import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5500

private theorem parent_block_8_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[8]! = true := by
  decide +kernel

private theorem parent_block_9_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[9]! = true := by
  decide +kernel

private theorem parent_block_10_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[10]! = true := by
  decide +kernel

private theorem parent_block_11_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[11]! = true := by
  decide +kernel

private theorem parent_block_12_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[12]! = true := by
  decide +kernel

private theorem parent_block_13_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[13]! = true := by
  decide +kernel

private theorem parent_block_14_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[14]! = true := by
  decide +kernel

private theorem parent_block_15_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[15]! = true := by
  decide +kernel

theorem one_exterior_blocks_2 {i : ℕ} (hLo : 8 ≤ i) (hHi : i < 16) :
    oneExteriorParentsCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_8_checked
  · exact parent_block_9_checked
  · exact parent_block_10_checked
  · exact parent_block_11_checked
  · exact parent_block_12_checked
  · exact parent_block_13_checked
  · exact parent_block_14_checked
  · exact parent_block_15_checked

end OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
