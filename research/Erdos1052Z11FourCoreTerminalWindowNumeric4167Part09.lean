import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4167_36 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock36 = true := by
  refine ⟨[(400633118235083392793894675564261887, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_36

theorem terminal_block_checked_4167_37 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock37 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_37

theorem terminal_block_checked_4167_38 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock38 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_38

theorem terminal_block_checked_4167_39 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock39 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_39

end OMA.Erdos1052Z11FourCoreTerminalWindow
