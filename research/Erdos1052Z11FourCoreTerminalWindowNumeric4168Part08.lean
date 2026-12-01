import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4168_45 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock45 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_45

theorem terminal_block_checked_4168_46 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock46 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_46

theorem terminal_block_checked_4168_47 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock47 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_47

end OMA.Erdos1052Z11FourCoreTerminalWindow
