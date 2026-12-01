import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin011
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin015
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin016
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin017
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0259
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0260
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0261
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0262
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0263
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0264
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0265
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0266
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0267
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0268
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0269
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0270
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0271
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0272
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0273
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0274
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0275

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixWeight488)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00090_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 222800780807521697791 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523965341613 25364273089539473407 222800780807521697791 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00055_457,
      near_prefix_0_join_00059_457,
      near_prefix_0_join_00075_457,
      near_prefix_0_join_00079_457,
      near_prefix_0_join_00083_457,
      near_prefix_0_join_00085_457,
      near_prefix_0_join_00087_457,
      near_prefix_0_join_00088_457,
      near_prefix_0_join_00089_457,
      near_prefix_0_numeric_01588_457,
      near_prefix_0_numeric_01589_457,
      near_prefix_0_numeric_01590_457,
      near_prefix_0_numeric_01591_457,
      near_prefix_0_numeric_01592_457,
      near_prefix_0_numeric_01593_457,
      near_prefix_0_numeric_01594_457,
      near_prefix_0_numeric_01595_457,
      near_prefix_0_numeric_01596_457,
      near_prefix_0_numeric_01597_457,
      near_prefix_0_numeric_01598_457,
      near_prefix_0_numeric_01599_457, trivial⟩

theorem near_prefix_0_join_00091_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 = [1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01600_457,
      near_prefix_0_numeric_01601_457,
      near_prefix_0_numeric_01602_457,
      near_prefix_0_numeric_01603_457,
      near_prefix_0_numeric_01604_457,
      near_prefix_0_numeric_01605_457,
      near_prefix_0_numeric_01606_457,
      near_prefix_0_numeric_01607_457,
      near_prefix_0_numeric_01608_457,
      near_prefix_0_numeric_01609_457,
      near_prefix_0_numeric_01610_457,
      near_prefix_0_numeric_01611_457,
      near_prefix_0_numeric_01612_457,
      near_prefix_0_numeric_01613_457,
      near_prefix_0_numeric_01614_457, trivial⟩

theorem near_prefix_0_join_00092_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 = [383634630657928331263, 421232720687428272127, 487300670404803166207, 498650091216252698623, 574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00091_457,
      near_prefix_0_numeric_01615_457,
      near_prefix_0_numeric_01616_457,
      near_prefix_0_numeric_01617_457,
      near_prefix_0_numeric_01618_457,
      near_prefix_0_numeric_01619_457,
      near_prefix_0_numeric_01620_457,
      near_prefix_0_numeric_01621_457,
      near_prefix_0_numeric_01622_457,
      near_prefix_0_numeric_01623_457,
      near_prefix_0_numeric_01624_457,
      near_prefix_0_numeric_01625_457,
      near_prefix_0_numeric_01626_457,
      near_prefix_0_numeric_01627_457,
      near_prefix_0_numeric_01628_457,
      near_prefix_0_numeric_01629_457,
      near_prefix_0_numeric_01630_457,
      near_prefix_0_numeric_01631_457, trivial⟩

theorem near_prefix_0_join_00093_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 = [842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01632_457,
      near_prefix_0_numeric_01633_457,
      near_prefix_0_numeric_01634_457,
      near_prefix_0_numeric_01635_457,
      near_prefix_0_numeric_01636_457,
      near_prefix_0_numeric_01637_457,
      near_prefix_0_numeric_01638_457,
      near_prefix_0_numeric_01639_457,
      near_prefix_0_numeric_01640_457,
      near_prefix_0_numeric_01641_457,
      near_prefix_0_numeric_01642_457,
      near_prefix_0_numeric_01643_457,
      near_prefix_0_numeric_01644_457,
      near_prefix_0_numeric_01645_457,
      near_prefix_0_numeric_01646_457, trivial⟩

theorem near_prefix_0_join_00094_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 648147725985517666303 = true := by
  unfold nearPrefixHeadCheck457
  have hVeto : nearPrefixVeto457 314422407899058274303 383634630657928331263 = false := by decide +kernel
  have hWeight : ([314422407899058274303, 383634630657928331263, 487300670404803166207, 648147725985517666303].map nearPrefixWeight488).sum +
      nearPrefixWeight488 25364273089539473407 + 31 = 204 := by decide +kernel
  rewrite [hVeto, hWeight]
  refine near_prefix_late_check_of_choices_457 (veto := false) (fuel := 3)
    (k := 5) (prev := 648147725985517666303) (R := (nearPrefixProducts 57541523965341613 25364273089539473407 [314422407899058274303, 383634630657928331263, 487300670404803166207, 648147725985517666303])) (acc := 204)
    (rows := [(27869410607018449829887,20,282), (28518499930082815921663,9,271), (30168330516741023596543,19,281), (35041293895100411982967,3,265), (39212932150208625594367,12,274), (43881208024350580539391,24,286), (45363262387468670484607,7,269), (45546842034530097485311,9,271), (45546842632128360292351,13,275), (52312028114205820387327,16,278), (53917788955420250865421,1,263), (57036999860165631842623,6,268), (60336654983836014215167,39,301), (60336660955433136406351,4,266), (71425588636049933614207,7,269), (87762156118087246450687,12,274), (87762416054060474957647,4,266), (91093684069060194970621,1,263), (96363567882850084585471,21,283), (101141889185838745468927,14,276), (103892062574753683079167,42,304), (107835577906855462346497,1,263), (114073671855294082177663,7,269), (114073999773451109268991,9,271), (117926762237962366222207,7,269), (140165173746470093213623,3,265), (148273919618275713844207,4,266), (156608692452209862791167,12,274), (165925815675259499577343,42,304)]) ?_ ?_
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
    exact ⟨near_prefix_0_numeric_01647_457,
      near_prefix_0_numeric_01648_457,
      near_prefix_0_numeric_01649_457,
      near_prefix_0_numeric_01650_457,
      near_prefix_0_numeric_01651_457,
      near_prefix_0_numeric_01652_457,
      near_prefix_0_numeric_01653_457,
      near_prefix_0_numeric_01654_457,
      near_prefix_0_numeric_01655_457,
      near_prefix_0_numeric_01656_457,
      near_prefix_0_numeric_01657_457,
      near_prefix_0_numeric_01658_457,
      near_prefix_0_numeric_01659_457,
      near_prefix_0_numeric_01660_457,
      near_prefix_0_numeric_01661_457,
      near_prefix_0_numeric_01662_457,
      near_prefix_0_numeric_01663_457,
      near_prefix_0_numeric_01664_457,
      near_prefix_0_numeric_01665_457,
      near_prefix_0_numeric_01666_457,
      near_prefix_0_numeric_01667_457,
      near_prefix_0_numeric_01668_457,
      near_prefix_0_numeric_01669_457,
      near_prefix_0_numeric_01670_457,
      near_prefix_0_numeric_01671_457,
      near_prefix_0_numeric_01672_457,
      near_prefix_0_numeric_01673_457,
      near_prefix_0_numeric_01674_457,
      near_prefix_0_numeric_01675_457, trivial⟩

#print axioms near_prefix_0_join_00094_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
