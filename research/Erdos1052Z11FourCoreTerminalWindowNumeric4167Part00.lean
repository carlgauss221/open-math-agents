import Erdos1052Z11FourCoreTerminalWindowNumericBase
import Erdos1052Z11FourCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11FourCoreTerminalWindow

open OMA.Erdos1052Z11FourCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4167_0 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 7), (121, .factor 17),
     (14641, .factor 719), (1771561, .factor 7),
     (214358881, .factor 233), (25937424601, .fermat),
     (3138428376721, .factor 7), (379749833583241, .factor 89),
     (907039141, .factor 7), (109751736061, .fermat),
     (13279960063381, .factor 37), (1606875167669101, .factor 7),
     (2147477503, .factor 1933), (259844777863, .factor 17),
     (31441218121423, .fermat), (3804387392692183, .factor 163),
     (2147483647, .factor 5), (259845521287, .factor 5),
     (31441308075727, .factor 5), (3804398277162967, .factor 5),
     (2618044087, .factor 5), (316783334527, .factor 5),
     (38330783477767, .factor 5), (4638024800809807, .factor 5),
     (3429742051, .factor 7), (414998788171, .fermat),
     (50214853368691, .factor 47), (6075997257611611, .factor 7),
     (16240345087, .factor 5), (1965081755527, .factor 5),
     (237774892418767, .factor 5), (27437936767, .factor 5),
     (3319990348807, .factor 5), (401718832205647, .factor 5),
     (165030587263, .factor 59), (19968701058823, .factor 29),
     (2416212828117583, .fermat), (1965081755647, .factor 5),
     (237774892433287, .factor 5), (2078764168447, .factor 5),
     (251530464382087, .factor 5), (237406436816383, .fermat),
     (599713149831883, .factor 73), (57541523968855453, .factor 541)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_0

theorem terminal_block_checked_4167_1 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock1 = true := by
  refine ⟨[(4464112057709485886209, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_1

theorem terminal_block_checked_4167_2 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_2

theorem terminal_block_checked_4167_3 :
    ∃ overrides, checkFourCoreTerminalBases2446 4167 5030503003117271691855043444853734954 overrides
      fourCoreTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4167_3

end OMA.Erdos1052Z11FourCoreTerminalWindow
