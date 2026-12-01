import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4167_12 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock12 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_12

theorem terminal_block_checked_4167_13 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock13 = true := by
  refine ⟨[(3586625508860234213374251884077184983, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_13

theorem terminal_block_checked_4167_14 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock14 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_14

theorem terminal_block_checked_4167_15 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock15 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_15

end OMA.Erdos1052Z11FourCoreTerminalWindow
