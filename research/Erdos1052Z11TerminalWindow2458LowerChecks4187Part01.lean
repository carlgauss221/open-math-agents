import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4187_3 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock3 = true := by
  refine ⟨[(5414947732520801693927833880327805001, .factor 13)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_3

theorem lower_terminal_block_checked_4187_4 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock4 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_4

theorem lower_terminal_block_checked_4187_5 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock5 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_5

theorem lower_terminal_block_checked_4187_6 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock6 = true := by
  refine ⟨[(23879660320838616840630945487, .factor 5)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_6

end OMA.Erdos1052Z11TerminalWindowAt2458
