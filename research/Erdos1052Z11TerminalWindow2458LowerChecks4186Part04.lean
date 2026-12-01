import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4186_13 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock13 = true := by
  refine ⟨[(569082762245453950135269047587277, .factor 17)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_13

theorem lower_terminal_block_checked_4186_14 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock14 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_14

theorem lower_terminal_block_checked_4186_15 :
    ∃ overrides, checkTerminalBases2458 4186 102516590218701708247265623568462455520 overrides
      pairCoreTerminalBaseBlock15 = true := by
  refine ⟨[(3013014309434234792852618642837813, .factor 7)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4186_15

end OMA.Erdos1052Z11TerminalWindowAt2458
