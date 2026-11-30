import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5500

private theorem parent_block_16_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[16]! = true := by
  decide +kernel

private theorem parent_block_17_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[17]! = true := by
  decide +kernel

private theorem parent_block_18_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[18]! = true := by
  decide +kernel

private theorem parent_block_19_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[19]! = true := by
  decide +kernel

private theorem parent_block_20_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[20]! = true := by
  decide +kernel

private theorem parent_block_21_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[21]! = true := by
  decide +kernel

private theorem parent_block_22_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[22]! = true := by
  decide +kernel

private theorem parent_block_23_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[23]! = true := by
  decide +kernel

theorem one_exterior_blocks_3 {i : ℕ} (hLo : 16 ≤ i) (hHi : i < 24) :
    oneExteriorParentsCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_16_checked
  · exact parent_block_17_checked
  · exact parent_block_18_checked
  · exact parent_block_19_checked
  · exact parent_block_20_checked
  · exact parent_block_21_checked
  · exact parent_block_22_checked
  · exact parent_block_23_checked

end OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
