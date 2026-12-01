import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin001
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin003
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin006
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin007
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin009
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin010
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0147
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0148
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0149
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0150
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0151

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00055_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 202913604079687311403 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00801_457,
      near_prefix_1_numeric_00802_457,
      near_prefix_1_numeric_00803_457,
      near_prefix_1_numeric_00804_457,
      near_prefix_1_numeric_00805_457,
      near_prefix_1_numeric_00806_457,
      near_prefix_1_numeric_00807_457,
      near_prefix_1_numeric_00808_457, trivial⟩

theorem near_prefix_1_join_00056_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 222800780807521697791 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00809_457,
      near_prefix_1_numeric_00810_457,
      near_prefix_1_numeric_00811_457,
      near_prefix_1_numeric_00812_457,
      near_prefix_1_numeric_00813_457,
      near_prefix_1_numeric_00814_457,
      near_prefix_1_numeric_00815_457, trivial⟩

theorem near_prefix_1_join_00057_457 : nearPrefixProfileCheck457 57541523965341613 40509232342592651263  = true := by
  unfold nearPrefixProfileCheck457
  have hChoices : nearPrefixFirstChoices488 57541523965341613 40509232342592651263  = [62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747, 111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00009_457,
      near_prefix_1_join_00019_457,
      near_prefix_1_join_00031_457,
      near_prefix_1_join_00038_457,
      near_prefix_1_join_00045_457,
      near_prefix_1_join_00053_457,
      near_prefix_1_join_00054_457,
      near_prefix_1_join_00055_457,
      near_prefix_1_join_00056_457,
      near_prefix_1_numeric_00816_457,
      near_prefix_1_numeric_00817_457,
      near_prefix_1_numeric_00818_457,
      near_prefix_1_numeric_00819_457,
      near_prefix_1_numeric_00820_457,
      near_prefix_1_numeric_00821_457, trivial⟩

#print axioms near_prefix_1_join_00057_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
