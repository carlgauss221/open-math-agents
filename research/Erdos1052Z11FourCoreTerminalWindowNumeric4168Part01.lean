import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4168_4 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_4

theorem terminal_block_checked_4168_5 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock5 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_5

theorem terminal_block_checked_4168_6 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock6 = true := by
  refine ⟨[(284541381018118081546306297875173, .factor 131)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_6

theorem terminal_block_checked_4168_7 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock7 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_7

end OMA.Erdos1052Z11FourCoreTerminalWindow
