import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4168_13 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock13 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_13

theorem terminal_block_checked_4168_14 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock14 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_14

theorem terminal_block_checked_4168_15 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock15 = true := by
  refine ⟨[(10778770158700189949408684227820237, .factor 97)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_15

theorem terminal_block_checked_4168_16 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock16 = true := by
  refine ⟨[(194093826721710601327453252229129, .factor 41), (24293919644196687674394583728552653, .factor 13),
     (200776195406584195656153622380533, .factor 13)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_16

end OMA.Erdos1052Z11FourCoreTerminalWindow
