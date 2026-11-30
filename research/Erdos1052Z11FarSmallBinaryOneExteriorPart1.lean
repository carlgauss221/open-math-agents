import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5500

private theorem parent_block_0_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[0]! = true := by
  decide +kernel

private theorem parent_block_1_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[1]! = true := by
  decide +kernel

private theorem parent_block_2_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[2]! = true := by
  decide +kernel

private theorem parent_block_3_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[3]! = true := by
  decide +kernel

private theorem parent_block_4_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[4]! = true := by
  decide +kernel

private theorem parent_block_5_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[5]! = true := by
  decide +kernel

private theorem parent_block_6_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[6]! = true := by
  decide +kernel

private theorem parent_block_7_checked :
    oneExteriorParentsCheck oneExteriorParentBlocks[7]! = true := by
  decide +kernel

theorem one_exterior_blocks_1 {i : ℕ} (hLo : 0 ≤ i) (hHi : i < 8) :
    oneExteriorParentsCheck oneExteriorParentBlocks[i]! = true := by
  interval_cases i
  · exact parent_block_0_checked
  · exact parent_block_1_checked
  · exact parent_block_2_checked
  · exact parent_block_3_checked
  · exact parent_block_4_checked
  · exact parent_block_5_checked
  · exact parent_block_6_checked
  · exact parent_block_7_checked

end OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
