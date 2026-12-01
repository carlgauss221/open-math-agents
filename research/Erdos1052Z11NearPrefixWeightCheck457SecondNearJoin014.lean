import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin008
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin009
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin011
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin012
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin013
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0192
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0193
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0194
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0195
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0196
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0197
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0198
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0199
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0200
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0201
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0202
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0203
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0204
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0205
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0206

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixWeight488)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00070_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 222800780807521697791 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00043_457,
      near_prefix_2_join_00045_457,
      near_prefix_2_join_00059_457,
      near_prefix_2_join_00063_457,
      near_prefix_2_join_00065_457,
      near_prefix_2_join_00067_457,
      near_prefix_2_join_00068_457,
      near_prefix_2_join_00069_457,
      near_prefix_2_numeric_01110_457,
      near_prefix_2_numeric_01111_457,
      near_prefix_2_numeric_01112_457,
      near_prefix_2_numeric_01113_457,
      near_prefix_2_numeric_01114_457,
      near_prefix_2_numeric_01115_457,
      near_prefix_2_numeric_01116_457,
      near_prefix_2_numeric_01117_457,
      near_prefix_2_numeric_01118_457,
      near_prefix_2_numeric_01119_457,
      near_prefix_2_numeric_01120_457,
      near_prefix_2_numeric_01121_457, trivial⟩

theorem near_prefix_2_join_00071_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 = [1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01122_457,
      near_prefix_2_numeric_01123_457,
      near_prefix_2_numeric_01124_457,
      near_prefix_2_numeric_01125_457,
      near_prefix_2_numeric_01126_457,
      near_prefix_2_numeric_01127_457,
      near_prefix_2_numeric_01128_457,
      near_prefix_2_numeric_01129_457,
      near_prefix_2_numeric_01130_457,
      near_prefix_2_numeric_01131_457,
      near_prefix_2_numeric_01132_457,
      near_prefix_2_numeric_01133_457,
      near_prefix_2_numeric_01134_457, trivial⟩

theorem near_prefix_2_join_00072_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00071_457,
      near_prefix_2_numeric_01135_457,
      near_prefix_2_numeric_01136_457,
      near_prefix_2_numeric_01137_457,
      near_prefix_2_numeric_01138_457,
      near_prefix_2_numeric_01139_457,
      near_prefix_2_numeric_01140_457,
      near_prefix_2_numeric_01141_457,
      near_prefix_2_numeric_01142_457,
      near_prefix_2_numeric_01143_457,
      near_prefix_2_numeric_01144_457,
      near_prefix_2_numeric_01145_457,
      near_prefix_2_numeric_01146_457,
      near_prefix_2_numeric_01147_457,
      near_prefix_2_numeric_01148_457,
      near_prefix_2_numeric_01149_457, trivial⟩

theorem near_prefix_2_join_00073_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_01150_457,
      near_prefix_2_numeric_01151_457,
      near_prefix_2_numeric_01152_457,
      near_prefix_2_numeric_01153_457,
      near_prefix_2_numeric_01154_457,
      near_prefix_2_numeric_01155_457,
      near_prefix_2_numeric_01156_457,
      near_prefix_2_numeric_01157_457,
      near_prefix_2_numeric_01158_457,
      near_prefix_2_numeric_01159_457,
      near_prefix_2_numeric_01160_457,
      near_prefix_2_numeric_01161_457,
      near_prefix_2_numeric_01162_457,
      near_prefix_2_numeric_01163_457, trivial⟩

theorem near_prefix_2_join_00074_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 648147725985517666303 = true := by
  unfold nearPrefixHeadCheck457
  have hVeto : nearPrefixVeto457 314422407899058274303 383634630657928331263 = false := by decide +kernel
  have hWeight : ([314422407899058274303, 383634630657928331263, 487300670404803166207, 648147725985517666303].map nearPrefixWeight488).sum +
      nearPrefixWeight488 25364273089539473407 + 31 = 204 := by decide +kernel
  rewrite [hVeto, hWeight]
  refine near_prefix_late_check_of_choices_457 (veto := false) (fuel := 3)
    (k := 5) (prev := 648147725985517666303) (R := (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303, 383634630657928331263, 487300670404803166207, 648147725985517666303])) (acc := 204)
    (rows := [(27869410607018449829887,20,282), (28518499930082815921663,9,271), (30168330516741023596543,19,281), (35041293895100411982967,3,265), (39212932150208625594367,12,274), (43881208024350580539391,24,286), (45363262387468670484607,7,269), (45546842034530097485311,9,271), (45546842632128360292351,13,275), (52312028114205820387327,16,278), (53917788955420250865421,1,263), (57036999860165631842623,6,268), (60336654983836014215167,39,301), (60336660955433136406351,4,266), (71425588636049933614207,7,269), (87762156118087246450687,12,274), (87762416054060474957647,4,266), (91093684069060194970621,1,263), (96363567882850084585471,21,283), (101141889185838745468927,14,276), (103892062574753683079167,42,304), (107835577906855462346497,1,263), (114073671855294082177663,7,269), (114073999773451109268991,9,271), (117926762237962366222207,7,269), (140165173746470093213623,3,265), (148273919618275713844207,4,266), (156608692452209862791167,12,274), (165925815675259499577343,42,304)]) ?_ ?_
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
    exact ⟨near_prefix_2_numeric_01164_457,
      near_prefix_2_numeric_01165_457,
      near_prefix_2_numeric_01166_457,
      near_prefix_2_numeric_01167_457,
      near_prefix_2_numeric_01168_457,
      near_prefix_2_numeric_01169_457,
      near_prefix_2_numeric_01170_457,
      near_prefix_2_numeric_01171_457,
      near_prefix_2_numeric_01172_457,
      near_prefix_2_numeric_01173_457,
      near_prefix_2_numeric_01174_457,
      near_prefix_2_numeric_01175_457,
      near_prefix_2_numeric_01176_457,
      near_prefix_2_numeric_01177_457,
      near_prefix_2_numeric_01178_457,
      near_prefix_2_numeric_01179_457,
      near_prefix_2_numeric_01180_457,
      near_prefix_2_numeric_01181_457,
      near_prefix_2_numeric_01182_457,
      near_prefix_2_numeric_01183_457,
      near_prefix_2_numeric_01184_457,
      near_prefix_2_numeric_01185_457,
      near_prefix_2_numeric_01186_457,
      near_prefix_2_numeric_01187_457,
      near_prefix_2_numeric_01188_457,
      near_prefix_2_numeric_01189_457,
      near_prefix_2_numeric_01190_457,
      near_prefix_2_numeric_01191_457,
      near_prefix_2_numeric_01192_457, trivial⟩

#print axioms near_prefix_2_join_00074_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
