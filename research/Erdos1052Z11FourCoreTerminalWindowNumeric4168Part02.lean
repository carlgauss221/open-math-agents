import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4168_8 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock8 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_8

theorem terminal_block_checked_4168_9 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock9 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_9

theorem terminal_block_checked_4168_10 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock10 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_10

theorem terminal_block_checked_4168_11 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock11 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_11

theorem terminal_block_checked_4168_12 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock12 = true := by
  refine ⟨[(12832649868518838518892436913681, .factor 5), (232673532337553809214569113507533327, .factor 37)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_12

end OMA.Erdos1052Z11FourCoreTerminalWindow
