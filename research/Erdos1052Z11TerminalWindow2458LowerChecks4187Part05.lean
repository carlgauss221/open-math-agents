import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4187_16 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock16 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_16

theorem lower_terminal_block_checked_4187_17 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock17 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_17

theorem lower_terminal_block_checked_4187_18 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock18 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_18

theorem lower_terminal_block_checked_4187_19 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock19 = true := by
  refine ⟨[(1279704461437321866200141918258829007, .factor 5)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_19

end OMA.Erdos1052Z11TerminalWindowAt2458
