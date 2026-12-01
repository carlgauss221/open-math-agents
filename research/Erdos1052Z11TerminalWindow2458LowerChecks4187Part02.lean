import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4187_7 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock7 = true := by
  refine ⟨[(200776195406584195656037468664503, .factor 17)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_7

theorem lower_terminal_block_checked_4187_8 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock8 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_8

theorem lower_terminal_block_checked_4187_9 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock9 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_9

end OMA.Erdos1052Z11TerminalWindowAt2458
