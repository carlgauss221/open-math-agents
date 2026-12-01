import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin018
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0276
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0277
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0278
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0279
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0280
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0281
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0282
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0283
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0284
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0285
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0286

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixWeight488)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00095_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 = [648147725985517666303, 842465452428012702013, 935394667426513682431, 942757631008264484863, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00094_457,
      near_prefix_0_numeric_01676_457,
      near_prefix_0_numeric_01677_457,
      near_prefix_0_numeric_01678_457,
      near_prefix_0_numeric_01679_457,
      near_prefix_0_numeric_01680_457,
      near_prefix_0_numeric_01681_457,
      near_prefix_0_numeric_01682_457,
      near_prefix_0_numeric_01683_457,
      near_prefix_0_numeric_01684_457,
      near_prefix_0_numeric_01685_457,
      near_prefix_0_numeric_01686_457,
      near_prefix_0_numeric_01687_457,
      near_prefix_0_numeric_01688_457, trivial⟩

theorem near_prefix_0_join_00096_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 648147725985517666303 = true := by
  unfold nearPrefixHeadCheck457
  have hVeto : nearPrefixVeto457 314422407899058274303 383634630657928331263 = false := by decide +kernel
  have hWeight : ([314422407899058274303, 383634630657928331263, 498650091216252698623, 648147725985517666303].map nearPrefixWeight488).sum +
      nearPrefixWeight488 25364273089539473407 + 31 = 197 := by decide +kernel
  rewrite [hVeto, hWeight]
  refine near_prefix_late_check_of_choices_457 (veto := false) (fuel := 3)
    (k := 5) (prev := 648147725985517666303) (R := (nearPrefixProducts 57541523965341613 25364273089539473407 [314422407899058274303, 383634630657928331263, 498650091216252698623, 648147725985517666303])) (acc := 197)
    (rows := [(10884592478940280645777,1,263), (10953302443211727306751,22,284), (10970302006087645134847,22,284), (11514279657385052751871,11,273), (13479447061990845223993,1,263), (17383762203182467708417,1,263), (17520646718308761651703,3,265), (17856397159012483403551,5,267), (18505519322966204489971,2,264), (19606468684492554823507,2,264), (27869410607018449829887,20,282), (28518499930082815921663,9,271), (30168330516741023596543,19,281), (35041293895100411982967,3,265), (39212932150208625594367,12,274), (43881208024350580539391,24,286), (45363262387468670484607,7,269), (45546842034530097485311,9,271), (45546842632128360292351,13,275), (52312028114205820387327,16,278), (53917788955420250865421,1,263), (57036999860165631842623,6,268), (60336654983836014215167,39,301), (60336660955433136406351,4,266), (71425588636049933614207,7,269), (87762156118087246450687,12,274), (87762416054060474957647,4,266), (91093684069060194970621,1,263)]) ?_ ?_
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
    exact ⟨near_prefix_0_numeric_01689_457,
      near_prefix_0_numeric_01690_457,
      near_prefix_0_numeric_01691_457,
      near_prefix_0_numeric_01692_457,
      near_prefix_0_numeric_01693_457,
      near_prefix_0_numeric_01694_457,
      near_prefix_0_numeric_01695_457,
      near_prefix_0_numeric_01696_457,
      near_prefix_0_numeric_01697_457,
      near_prefix_0_numeric_01698_457,
      near_prefix_0_numeric_01699_457,
      near_prefix_0_numeric_01700_457,
      near_prefix_0_numeric_01701_457,
      near_prefix_0_numeric_01702_457,
      near_prefix_0_numeric_01703_457,
      near_prefix_0_numeric_01704_457,
      near_prefix_0_numeric_01705_457,
      near_prefix_0_numeric_01706_457,
      near_prefix_0_numeric_01707_457,
      near_prefix_0_numeric_01708_457,
      near_prefix_0_numeric_01709_457,
      near_prefix_0_numeric_01710_457,
      near_prefix_0_numeric_01711_457,
      near_prefix_0_numeric_01712_457,
      near_prefix_0_numeric_01713_457,
      near_prefix_0_numeric_01714_457,
      near_prefix_0_numeric_01715_457,
      near_prefix_0_numeric_01716_457, trivial⟩

theorem near_prefix_0_join_00097_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 498650091216252698623 = [648147725985517666303, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00096_457,
      near_prefix_0_numeric_01717_457,
      near_prefix_0_numeric_01718_457,
      near_prefix_0_numeric_01719_457,
      near_prefix_0_numeric_01720_457,
      near_prefix_0_numeric_01721_457,
      near_prefix_0_numeric_01722_457,
      near_prefix_0_numeric_01723_457,
      near_prefix_0_numeric_01724_457,
      near_prefix_0_numeric_01725_457,
      near_prefix_0_numeric_01726_457,
      near_prefix_0_numeric_01727_457,
      near_prefix_0_numeric_01728_457,
      near_prefix_0_numeric_01729_457, trivial⟩

theorem near_prefix_0_join_00098_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 = [574669824898593973831, 648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01730_457,
      near_prefix_0_numeric_01731_457,
      near_prefix_0_numeric_01732_457,
      near_prefix_0_numeric_01733_457,
      near_prefix_0_numeric_01734_457,
      near_prefix_0_numeric_01735_457,
      near_prefix_0_numeric_01736_457,
      near_prefix_0_numeric_01737_457,
      near_prefix_0_numeric_01738_457,
      near_prefix_0_numeric_01739_457,
      near_prefix_0_numeric_01740_457,
      near_prefix_0_numeric_01741_457,
      near_prefix_0_numeric_01742_457,
      near_prefix_0_numeric_01743_457,
      near_prefix_0_numeric_01744_457,
      near_prefix_0_numeric_01745_457, trivial⟩

theorem near_prefix_0_join_00099_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 574669824898593973831 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 574669824898593973831 = [648147725985517666303, 842465452428012702013, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01746_457,
      near_prefix_0_numeric_01747_457,
      near_prefix_0_numeric_01748_457,
      near_prefix_0_numeric_01749_457,
      near_prefix_0_numeric_01750_457,
      near_prefix_0_numeric_01751_457,
      near_prefix_0_numeric_01752_457,
      near_prefix_0_numeric_01753_457,
      near_prefix_0_numeric_01754_457,
      near_prefix_0_numeric_01755_457,
      near_prefix_0_numeric_01756_457,
      near_prefix_0_numeric_01757_457, trivial⟩

#print axioms near_prefix_0_join_00099_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
