import Erdos1052Z11PairCoreTerminalWindowNumericBase
import Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

namespace OMA.Erdos1052Z11PairCoreTerminalWindow

open OMA.Erdos1052Z11PairCoreSuccessorData2446

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

theorem terminal_block_checked_4165_0 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock0 = true := by
  refine ⟨[(1, .factor 31), (121, .fermat),
     (14641, .factor 7), (1771561, .factor 17),
     (214358881, .factor 47), (25937424601, .factor 7),
     (3138428376721, .fermat), (379749833583241, .factor 3089),
     (45949729863572161, .factor 7), (907039141, .fermat),
     (109751736061, .factor 103), (13279960063381, .factor 7),
     (1606875167669101, .fermat), (2147477503, .factor 5),
     (259844777863, .factor 5), (31441218121423, .factor 5),
     (3804387392692183, .factor 5), (2147483647, .factor 17),
     (259845521287, .fermat), (31441308075727, .factor 7),
     (3804398277162967, .factor 59), (2618044087, .factor 11),
     (316783334527, .factor 23), (38330783477767, .factor 7),
     (4638024800809807, .factor 61), (3429742051, .factor 11),
     (414998788171, .factor 61), (50214853368691, .factor 7),
     (6075997257611611, .factor 61), (16240345087, .factor 11),
     (1965081755527, .factor 13), (237774892418767, .factor 7),
     (28770761982670807, .factor 9203), (27437936767, .factor 11),
     (3319990348807, .fermat), (401718832205647, .factor 79),
     (165030587263, .factor 5), (19968701058823, .factor 5),
     (2416212828117583, .factor 5), (1965081755647, .factor 11),
     (237774892433287, .factor 1049), (28770761984427727, .factor 29),
     (2078764168447, .factor 11), (251530464382087, .factor 13),
     (30435186190232527, .factor 7), (237406436816383, .factor 5),
     (28726178854782343, .factor 5), (599713149831883, .factor 5),
     (28770761984442367, .factor 11)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_0

theorem terminal_block_checked_4165_1 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock1 = true := by
  refine ⟨[(117447221676275593627321263535321, .factor 19), (119243628506736876870865834259497, .factor 7)], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_1

theorem terminal_block_checked_4165_2 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock2 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_2

theorem terminal_block_checked_4165_3 :
    ∃ overrides, checkPairCoreTerminalBases2446 4165 97384179136880779306576360836238548008 overrides
      pairCoreTerminalBaseBlock3 = true := by
  refine ⟨[], ?_⟩
  decide +kernel

#print axioms terminal_block_checked_4165_3

end OMA.Erdos1052Z11PairCoreTerminalWindow
