import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4187_0 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 2687), (121, .factor 7),
     (14641, .factor 47), (1771561, .factor 41),
     (214358881, .factor 7), (25937424601, .factor 17),
     (3138428376721, .fermat 2), (379749833583241, .factor 7),
     (907039141, .factor 11), (109751736061, .factor 7),
     (13279960063381, .factor 19), (1606875167669101, .fermat 2),
     (2147477503, .factor 13), (259844777863, .factor 2851),
     (31441218121423, .factor 29), (3804387392692183, .factor 19),
     (2147483647, .factor 5), (259845521287, .factor 5),
     (31441308075727, .factor 5), (3804398277162967, .factor 5),
     (2618044087, .factor 5), (316783334527, .factor 5),
     (38330783477767, .factor 5), (4638024800809807, .factor 5),
     (3429742051, .fermat 2), (414998788171, .factor 7),
     (50214853368691, .factor 1319), (6075997257611611, .factor 29),
     (16240345087, .factor 5), (1965081755527, .factor 5),
     (237774892418767, .factor 5), (27437936767, .factor 5),
     (3319990348807, .factor 5), (401718832205647, .factor 5),
     (165030587263, .factor 223), (19968701058823, .factor 4931),
     (2416212828117583, .fermat 2), (1965081755647, .factor 5),
     (237774892433287, .factor 5), (2078764168447, .factor 5),
     (251530464382087, .factor 5), (237406436816383, .factor 7),
     (745083098120757549828620143, .factor 7), (599713149831883, .factor 19)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_0

theorem lower_terminal_block_checked_4187_1 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_1

theorem lower_terminal_block_checked_4187_2 :
    ∃ overrides, checkTerminalBases2458 4187 17748033788579147088317362702599740461 overrides
      pairCoreTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4187_2

end OMA.Erdos1052Z11TerminalWindowAt2458
