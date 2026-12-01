import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4187_20 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock20 = true := by
  refine ⟨[(23670283769699891628594168608474503, .factor 37)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_20

theorem lower_terminal_block_checked_4187_21 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock21 = true := by
  refine ⟨[(6579034371082950923260834226817189583, .factor 13)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_21

theorem lower_terminal_block_checked_4187_22 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock22 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_22

end OMA.Erdos1052Z11TerminalWindowAt2458
