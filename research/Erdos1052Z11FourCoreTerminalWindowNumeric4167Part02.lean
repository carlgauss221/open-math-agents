import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4167_8 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock8 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_8

theorem terminal_block_checked_4167_9 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock9 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_9

theorem terminal_block_checked_4167_10 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock10 = true := by
  refine ⟨[(29810910116419657762755410642659, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_10

theorem terminal_block_checked_4167_11 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock11 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_11

end OMA.Erdos1052Z11FourCoreTerminalWindow
