import Erdos1052Z11NearPrefixWeightCheck457FirstFartherJoin006
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0105
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0106
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0107
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0108
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0109
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0110
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0111
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0112
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0113
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0114
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherPage0115

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_join_00035_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00569_457,
      near_prefix_1_numeric_00570_457,
      near_prefix_1_numeric_00571_457,
      near_prefix_1_numeric_00572_457,
      near_prefix_1_numeric_00573_457,
      near_prefix_1_numeric_00574_457,
      near_prefix_1_numeric_00575_457,
      near_prefix_1_numeric_00576_457,
      near_prefix_1_numeric_00577_457,
      near_prefix_1_numeric_00578_457,
      near_prefix_1_numeric_00579_457,
      near_prefix_1_numeric_00580_457, trivial⟩

theorem near_prefix_1_join_00036_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303, 842465452428012702013, 921302829984080986111] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00581_457,
      near_prefix_1_numeric_00582_457,
      near_prefix_1_numeric_00583_457,
      near_prefix_1_numeric_00584_457,
      near_prefix_1_numeric_00585_457,
      near_prefix_1_numeric_00586_457,
      near_prefix_1_numeric_00587_457,
      near_prefix_1_numeric_00588_457,
      near_prefix_1_numeric_00589_457,
      near_prefix_1_numeric_00590_457, trivial⟩

theorem near_prefix_1_join_00037_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 40509232342592651263 104485412229994807747 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00591_457,
      near_prefix_1_numeric_00592_457,
      near_prefix_1_numeric_00593_457,
      near_prefix_1_numeric_00594_457,
      near_prefix_1_numeric_00595_457,
      near_prefix_1_numeric_00596_457,
      near_prefix_1_numeric_00597_457,
      near_prefix_1_numeric_00598_457,
      near_prefix_1_numeric_00599_457,
      near_prefix_1_numeric_00600_457, trivial⟩

theorem near_prefix_1_join_00038_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 104485412229994807747 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 40509232342592651263 104485412229994807747 = [111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 498650091216252698623, 527497616439822516223, 648147725985517666303] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_join_00032_457,
      near_prefix_1_join_00034_457,
      near_prefix_1_join_00035_457,
      near_prefix_1_join_00036_457,
      near_prefix_1_join_00037_457,
      near_prefix_1_numeric_00601_457,
      near_prefix_1_numeric_00602_457,
      near_prefix_1_numeric_00603_457,
      near_prefix_1_numeric_00604_457,
      near_prefix_1_numeric_00605_457,
      near_prefix_1_numeric_00606_457,
      near_prefix_1_numeric_00607_457, trivial⟩

theorem near_prefix_1_join_00039_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 222800780807521697791 = [487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_1_numeric_00610_457,
      near_prefix_1_numeric_00611_457,
      near_prefix_1_numeric_00612_457,
      near_prefix_1_numeric_00613_457,
      near_prefix_1_numeric_00614_457,
      near_prefix_1_numeric_00615_457,
      near_prefix_1_numeric_00616_457,
      near_prefix_1_numeric_00617_457,
      near_prefix_1_numeric_00618_457,
      near_prefix_1_numeric_00619_457,
      near_prefix_1_numeric_00620_457,
      near_prefix_1_numeric_00621_457,
      near_prefix_1_numeric_00622_457,
      near_prefix_1_numeric_00623_457,
      near_prefix_1_numeric_00624_457,
      near_prefix_1_numeric_00625_457,
      near_prefix_1_numeric_00626_457,
      near_prefix_1_numeric_00627_457, trivial⟩

#print axioms near_prefix_1_join_00039_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
