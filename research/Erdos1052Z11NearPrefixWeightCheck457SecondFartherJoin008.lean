import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin001
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin003
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin005
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin006
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin007
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0099
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0100
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0101
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0102
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0103
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0104
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0105

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00040_457 : nearPrefixAtFirstCheck457 57541523968855453 40509232342592651263 177917354031751407391 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00568_457,
      near_prefix_3_numeric_00569_457,
      near_prefix_3_numeric_00570_457,
      near_prefix_3_numeric_00571_457,
      near_prefix_3_numeric_00572_457,
      near_prefix_3_numeric_00573_457,
      near_prefix_3_numeric_00574_457,
      near_prefix_3_numeric_00575_457, trivial⟩

theorem near_prefix_3_join_00041_457 : nearPrefixAtFirstCheck457 57541523968855453 40509232342592651263 202913604079687311403 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00576_457,
      near_prefix_3_numeric_00577_457,
      near_prefix_3_numeric_00578_457,
      near_prefix_3_numeric_00579_457,
      near_prefix_3_numeric_00580_457,
      near_prefix_3_numeric_00581_457,
      near_prefix_3_numeric_00582_457, trivial⟩

theorem near_prefix_3_join_00042_457 : nearPrefixProfileCheck457 57541523968855453 40509232342592651263  = true := by
  unfold nearPrefixProfileCheck457
  have hChoices : nearPrefixFirstChoices488 57541523968855453 40509232342592651263  = [62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00008_457,
      near_prefix_3_join_00017_457,
      near_prefix_3_join_00027_457,
      near_prefix_3_join_00033_457,
      near_prefix_3_join_00039_457,
      near_prefix_3_join_00040_457,
      near_prefix_3_join_00041_457,
      near_prefix_3_numeric_00583_457,
      near_prefix_3_numeric_00584_457,
      near_prefix_3_numeric_00585_457,
      near_prefix_3_numeric_00586_457,
      near_prefix_3_numeric_00587_457,
      near_prefix_3_numeric_00588_457, trivial⟩

#print axioms near_prefix_3_join_00042_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
