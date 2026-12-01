import Erdos1052Z11TerminalWindow2458Kernel
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11TerminalWindowAt2458

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5000

theorem lower_terminal_block_checked_4189_0 :
    ∃ overrides, checkTerminalBases2458 4189 1227384230859960044742920734402713544 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(1, .fermat 2), (121, .factor 41),
     (14641, .factor 7), (1771561, .factor 17),
     (214358881, .fermat 2), (25937424601, .factor 7),
     (3138428376721, .factor 47), (379749833583241, .factor 89),
     (907039141, .factor 47), (109751736061, .factor 14251),
     (13279960063381, .factor 7), (1606875167669101, .factor 3793),
     (2147477503, .factor 5), (259844777863, .factor 5),
     (31441218121423, .factor 5), (3804387392692183, .factor 5),
     (2147483647, .factor 17), (259845521287, .fermat 2),
     (31441308075727, .factor 7), (3804398277162967, .factor 461),
     (2618044087, .factor 31), (316783334527, .fermat 2),
     (38330783477767, .factor 7), (4638024800809807, .fermat 2),
     (3429742051, .factor 47), (414998788171, .factor 19),
     (50214853368691, .factor 7), (16240345087, .factor 59),
     (1965081755527, .factor 13), (237774892418767, .factor 7),
     (27437936767, .factor 13), (3319990348807, .factor 139),
     (401718832205647, .fermat 2), (165030587263, .factor 5),
     (19968701058823, .factor 5), (2416212828117583, .factor 5),
     (1965081755647, .factor 277), (237774892433287, .factor 239),
     (2078764168447, .fermat 2), (251530464382087, .factor 13),
     (237406436816383, .factor 5), (599713149831883, .factor 5)], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4189_0

theorem lower_terminal_block_checked_4189_1 :
    ∃ overrides, checkTerminalBases2458 4189 1227384230859960044742920734402713544 overrides
      pairCoreTerminalBaseBlock1 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms lower_terminal_block_checked_4189_1

end OMA.Erdos1052Z11TerminalWindowAt2458
