import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4186_16 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock16 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_16

theorem lower_terminal_block_checked_4186_17 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock17 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_17

theorem lower_terminal_block_checked_4186_18 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock18 = true := by
  refine ⟨[(268980520839779198212271959048181, .factor 1229)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_18

theorem lower_terminal_block_checked_4186_19 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock19 = true := by
  refine ⟨[(8813952933823550455023264566741138957, .factor 1229)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_19

end OMA.Erdos1052Z11TerminalWindowAt2458
