import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4188_16 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock16 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_16

theorem lower_terminal_block_checked_4188_17 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock17 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_17

theorem lower_terminal_block_checked_4188_18 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock18 = true := by
  refine ⟨[(64584715209513216998476483098835661, .factor 5)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_18

theorem lower_terminal_block_checked_4188_19 :
    ∃ overrides, checkTerminalBases2458 4188 8874016894289573544158681351299870230 overrides
      pairCoreTerminalBaseBlock19 = true := by
  refine ⟨[(759184988881146489824335449030557, .factor 1229)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4188_19

end OMA.Erdos1052Z11TerminalWindowAt2458
