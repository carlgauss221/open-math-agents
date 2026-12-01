import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4168_22 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock22 = true := by
  refine ⟨[(616453023308657865171060684424828781, .factor 5), (847622905900763577740407811287808717, .factor 41),
     (869954958159729047703409938491243213, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_22

theorem terminal_block_checked_4168_23 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock23 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_23

theorem terminal_block_checked_4168_24 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock24 = true := by
  refine ⟨[(1793312574403043125995463370913142073, .factor 43)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_24

theorem terminal_block_checked_4168_25 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock25 = true := by
  refine ⟨[(32546643448642171510613292045303797, .factor 1223)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_25

theorem terminal_block_checked_4168_26 :
    ∃ overrides, checkFourCoreTerminalBases2446 4168 2515251501558635845927521722426867477 overrides
      fourCoreTerminalBaseBlock26 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4168_26

end OMA.Erdos1052Z11FourCoreTerminalWindow
