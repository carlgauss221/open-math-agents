import Erdos1052Z11NearPrefixWeightCheck457SecondFartherJoin005
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0080
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0081
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0082
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0083
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0084
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0085
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0086
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0087
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0088
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherPage0089

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_join_00030_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 = [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00461_457,
      near_prefix_3_numeric_00462_457,
      near_prefix_3_numeric_00463_457,
      near_prefix_3_numeric_00464_457,
      near_prefix_3_numeric_00465_457,
      near_prefix_3_numeric_00466_457,
      near_prefix_3_numeric_00467_457,
      near_prefix_3_numeric_00468_457,
      near_prefix_3_numeric_00469_457,
      near_prefix_3_numeric_00470_457,
      near_prefix_3_numeric_00471_457, trivial⟩

theorem near_prefix_3_join_00031_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 = [222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00472_457,
      near_prefix_3_numeric_00473_457,
      near_prefix_3_numeric_00474_457,
      near_prefix_3_numeric_00475_457,
      near_prefix_3_numeric_00476_457,
      near_prefix_3_numeric_00477_457,
      near_prefix_3_numeric_00478_457,
      near_prefix_3_numeric_00479_457,
      near_prefix_3_numeric_00480_457, trivial⟩

theorem near_prefix_3_join_00032_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 40509232342592651263 104485412229994807747 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303, 891203123142730227457, 921302829984080986111, 942757631008264484863] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00481_457,
      near_prefix_3_numeric_00482_457,
      near_prefix_3_numeric_00483_457,
      near_prefix_3_numeric_00484_457,
      near_prefix_3_numeric_00485_457,
      near_prefix_3_numeric_00486_457,
      near_prefix_3_numeric_00487_457,
      near_prefix_3_numeric_00488_457,
      near_prefix_3_numeric_00489_457, trivial⟩

theorem near_prefix_3_join_00033_457 : nearPrefixAtFirstCheck457 57541523968855453 40509232342592651263 104485412229994807747 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 40509232342592651263 104485412229994807747 = [117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 648147725985517666303] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_join_00029_457,
      near_prefix_3_join_00030_457,
      near_prefix_3_join_00031_457,
      near_prefix_3_join_00032_457,
      near_prefix_3_numeric_00490_457,
      near_prefix_3_numeric_00491_457,
      near_prefix_3_numeric_00492_457,
      near_prefix_3_numeric_00493_457,
      near_prefix_3_numeric_00494_457,
      near_prefix_3_numeric_00495_457, trivial⟩

theorem near_prefix_3_join_00034_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_3_numeric_00497_457,
      near_prefix_3_numeric_00498_457,
      near_prefix_3_numeric_00499_457,
      near_prefix_3_numeric_00500_457,
      near_prefix_3_numeric_00501_457,
      near_prefix_3_numeric_00502_457,
      near_prefix_3_numeric_00503_457,
      near_prefix_3_numeric_00504_457,
      near_prefix_3_numeric_00505_457,
      near_prefix_3_numeric_00506_457,
      near_prefix_3_numeric_00507_457,
      near_prefix_3_numeric_00508_457,
      near_prefix_3_numeric_00509_457,
      near_prefix_3_numeric_00510_457,
      near_prefix_3_numeric_00511_457,
      near_prefix_3_numeric_00512_457,
      near_prefix_3_numeric_00513_457,
      near_prefix_3_numeric_00514_457, trivial⟩

#print axioms near_prefix_3_join_00034_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
