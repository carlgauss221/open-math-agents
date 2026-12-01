import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4186_6 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock6 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_6

theorem lower_terminal_block_checked_4186_7 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock7 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_7

theorem lower_terminal_block_checked_4186_8 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock8 = true := by
  refine ⟨[(3954211706056538976082198517, .factor 659)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_8

end OMA.Erdos1052Z11TerminalWindowAt2458
