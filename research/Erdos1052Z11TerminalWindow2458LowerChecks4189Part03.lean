import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4189_11 :
    ∃ overrides, checkTerminalBases2458 4189 1227384230859960044742920734402713544 overrides
      pairCoreTerminalBaseBlock11 = true := by
  refine ⟨[(109531340598025112477717356462731223, .factor 5)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4189_11

theorem lower_terminal_block_checked_4189_12 :
    ∃ overrides, checkTerminalBases2458 4189 1227384230859960044742920734402713544 overrides
      pairCoreTerminalBaseBlock12 = true := by
  refine ⟨[(182613159091156539494836994047, .factor 563)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4189_12

theorem lower_terminal_block_checked_4189_13 :
    ∃ overrides, checkTerminalBases2458 4189 1227384230859960044742920734402713544 overrides
      pairCoreTerminalBaseBlock13 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4189_13

theorem lower_terminal_block_checked_4189_14 :
    ∃ overrides, checkTerminalBases2458 4189 1227384230859960044742920734402713544 overrides
      pairCoreTerminalBaseBlock14 = true := by
  refine ⟨[(8607376775798071966775763800710087, .factor 17), (1710241037331804039876225403903, .factor 5)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4189_14

end OMA.Erdos1052Z11TerminalWindowAt2458
