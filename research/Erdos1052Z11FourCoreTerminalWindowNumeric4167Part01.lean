import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4167_4 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock4 = true := by
  refine ⟨[(2961636799139730144821120293, .factor 7), (108600276526637424936749679747883, .factor 13)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_4

theorem terminal_block_checked_4167_5 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock5 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_5

theorem terminal_block_checked_4167_6 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock6 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_6

theorem terminal_block_checked_4167_7 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock7 = true := by
  refine ⟨[(1913838657739948010250475944967, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_7

end OMA.Erdos1052Z11FourCoreTerminalWindow
