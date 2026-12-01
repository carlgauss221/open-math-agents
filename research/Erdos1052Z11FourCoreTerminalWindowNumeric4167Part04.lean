import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4167_16 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock16 = true := by
  refine ⟨[(260373144172906263868861106885981821, .factor 157)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_16

theorem terminal_block_checked_4167_17 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock17 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_17

theorem terminal_block_checked_4167_18 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock18 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_18

theorem terminal_block_checked_4167_19 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock19 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_19

end OMA.Erdos1052Z11FourCoreTerminalWindow
