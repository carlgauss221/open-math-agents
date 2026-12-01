import Erdos1052Z11TerminalWindow2458Kernel

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 17000000
set_option exponentiation.threshold 5000

theorem terminal_upper_checked_4215_00 :
    ∃ overrides, checkTerminalBases2458 4215 190908469757492848934 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 7), (121, .factor 17),
     (14641, .fermat 2), (1771561, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_upper_checked_4215_00

theorem terminal_upper_checked_4215_04 :
    ∃ overrides, checkTerminalBases2458 4215 190908469757492848934 overrides
      pairCoreTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_upper_checked_4215_04

theorem terminal_upper_checked_4216_00 :
    ∃ overrides, checkTerminalBases2458 4216 47408514614843048620 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(11, .factor 5), (1331, .factor 5),
     (161051, .factor 5), (19487171, .factor 5)], ?_⟩
  decide +kernel

#print axioms terminal_upper_checked_4216_00

theorem terminal_upper_checked_4216_04 :
    ∃ overrides, checkTerminalBases2458 4216 47408514614843048620 overrides
      pairCoreTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_upper_checked_4216_04

end OMA.Erdos1052Z11TerminalWindowAt2458
