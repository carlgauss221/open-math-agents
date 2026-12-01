import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0167
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0168
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0169
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0170
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0171
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0172
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0173
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0174
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0175
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0176
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0177
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0178
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0179
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0180
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0181

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixWeight488)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00060_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 = [4380161736887551497871, 4633559988187553595391, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 30168330516741023596543] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01025_457,
      near_prefix_0_numeric_01026_457,
      near_prefix_0_numeric_01027_457,
      near_prefix_0_numeric_01028_457,
      near_prefix_0_numeric_01029_457,
      near_prefix_0_numeric_01030_457,
      near_prefix_0_numeric_01031_457,
      near_prefix_0_numeric_01032_457,
      near_prefix_0_numeric_01033_457,
      near_prefix_0_numeric_01034_457,
      near_prefix_0_numeric_01035_457,
      near_prefix_0_numeric_01036_457, trivial⟩

theorem near_prefix_0_join_00061_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 = [4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_01037_457,
      near_prefix_0_numeric_01038_457,
      near_prefix_0_numeric_01039_457,
      near_prefix_0_numeric_01040_457,
      near_prefix_0_numeric_01041_457,
      near_prefix_0_numeric_01042_457,
      near_prefix_0_numeric_01043_457,
      near_prefix_0_numeric_01044_457,
      near_prefix_0_numeric_01045_457,
      near_prefix_0_numeric_01046_457,
      near_prefix_0_numeric_01047_457,
      near_prefix_0_numeric_01048_457, trivial⟩

theorem near_prefix_0_join_00062_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2450808588881491496767 = true := by
  unfold nearPrefixHeadCheck457
  have hVeto : nearPrefixVeto457 222800780807521697791 383634630657928331263 = false := by decide +kernel
  have hWeight : ([222800780807521697791, 383634630657928331263, 527497616439822516223, 2450808588881491496767].map nearPrefixWeight488).sum +
      nearPrefixWeight488 25364273089539473407 + 31 = 179 := by decide +kernel
  rewrite [hVeto, hWeight]
  refine near_prefix_late_check_of_choices_457 (veto := false) (fuel := 3)
    (k := 5) (prev := 2450808588881491496767) (R := (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791, 383634630657928331263, 527497616439822516223, 2450808588881491496767])) (acc := 179)
    (rows := [(35041293895100411982967,3,265), (39212932150208625594367,12,274), (43881208024350580539391,24,286), (45363262387468670484607,7,269), (45546842034530097485311,9,271), (45546842632128360292351,13,275), (52312028114205820387327,16,278), (53917788955420250865421,1,263), (57036999860165631842623,6,268), (60336654983836014215167,39,301), (60336660955433136406351,4,266), (71425588636049933614207,7,269), (87762156118087246450687,12,274), (87762416054060474957647,4,266), (91093684069060194970621,1,263), (96363567882850084585471,21,283), (101141889185838745468927,14,276), (103892062574753683079167,42,304), (107835577906855462346497,1,263), (114073671855294082177663,7,269), (114073999773451109268991,9,271), (117926762237962366222207,7,269), (140165173746470093213623,3,265), (148273919618275713844207,4,266), (156608692452209862791167,12,274), (165925815675259499577343,42,304), (202283778371677490937853,1,263), (228147346695684972445471,5,267), (235853524475924732444413,1,263), (239461034749679768948911,4,266), (241345950371531281301503,15,277), (249497943131077687665343,6,268), (255308116139494302809983,7,269), (264999785091355018394623,10,272), (271981677421906042716751,4,266), (296547835363798594927867,2,264), (296547839236551427688413,1,263)]) ?_ ?_
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
    exact ⟨near_prefix_0_numeric_01049_457,
      near_prefix_0_numeric_01050_457,
      near_prefix_0_numeric_01051_457,
      near_prefix_0_numeric_01052_457,
      near_prefix_0_numeric_01053_457,
      near_prefix_0_numeric_01054_457,
      near_prefix_0_numeric_01055_457,
      near_prefix_0_numeric_01056_457,
      near_prefix_0_numeric_01057_457,
      near_prefix_0_numeric_01058_457,
      near_prefix_0_numeric_01059_457,
      near_prefix_0_numeric_01060_457,
      near_prefix_0_numeric_01061_457,
      near_prefix_0_numeric_01062_457,
      near_prefix_0_numeric_01063_457,
      near_prefix_0_numeric_01064_457,
      near_prefix_0_numeric_01065_457,
      near_prefix_0_numeric_01066_457,
      near_prefix_0_numeric_01067_457,
      near_prefix_0_numeric_01068_457,
      near_prefix_0_numeric_01069_457,
      near_prefix_0_numeric_01070_457,
      near_prefix_0_numeric_01071_457,
      near_prefix_0_numeric_01072_457,
      near_prefix_0_numeric_01073_457,
      near_prefix_0_numeric_01074_457,
      near_prefix_0_numeric_01075_457,
      near_prefix_0_numeric_01076_457,
      near_prefix_0_numeric_01077_457,
      near_prefix_0_numeric_01078_457,
      near_prefix_0_numeric_01079_457,
      near_prefix_0_numeric_01080_457,
      near_prefix_0_numeric_01081_457,
      near_prefix_0_numeric_01082_457,
      near_prefix_0_numeric_01083_457,
      near_prefix_0_numeric_01084_457,
      near_prefix_0_numeric_01085_457, trivial⟩

theorem near_prefix_0_join_00063_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 = true := by
  unfold nearPrefixHeadCheck457
  have hVeto : nearPrefixVeto457 222800780807521697791 383634630657928331263 = false := by decide +kernel
  have hWeight : ([222800780807521697791, 383634630657928331263, 527497616439822516223, 2721148123422585257983].map nearPrefixWeight488).sum +
      nearPrefixWeight488 25364273089539473407 + 31 = 206 := by decide +kernel
  rewrite [hVeto, hWeight]
  refine near_prefix_late_check_of_choices_457 (veto := false) (fuel := 3)
    (k := 5) (prev := 2721148123422585257983) (R := (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791, 383634630657928331263, 527497616439822516223, 2721148123422585257983])) (acc := 206)
    (rows := [(17383762203182467708417,1,263), (17520646718308761651703,3,265), (17856397159012483403551,5,267), (18505519322966204489971,2,264), (19606468684492554823507,2,264), (27869410607018449829887,20,282), (28518499930082815921663,9,271), (30168330516741023596543,19,281), (35041293895100411982967,3,265), (39212932150208625594367,12,274), (43881208024350580539391,24,286), (45363262387468670484607,7,269), (45546842034530097485311,9,271), (45546842632128360292351,13,275), (52312028114205820387327,16,278), (53917788955420250865421,1,263), (57036999860165631842623,6,268), (60336654983836014215167,39,301), (60336660955433136406351,4,266), (71425588636049933614207,7,269), (87762156118087246450687,12,274), (87762416054060474957647,4,266), (91093684069060194970621,1,263), (96363567882850084585471,21,283), (101141889185838745468927,14,276), (103892062574753683079167,42,304), (107835577906855462346497,1,263), (114073671855294082177663,7,269), (114073999773451109268991,9,271), (117926762237962366222207,7,269)]) ?_ ?_
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
    exact ⟨near_prefix_0_numeric_01086_457,
      near_prefix_0_numeric_01087_457,
      near_prefix_0_numeric_01088_457,
      near_prefix_0_numeric_01089_457,
      near_prefix_0_numeric_01090_457,
      near_prefix_0_numeric_01091_457,
      near_prefix_0_numeric_01092_457,
      near_prefix_0_numeric_01093_457,
      near_prefix_0_numeric_01094_457,
      near_prefix_0_numeric_01095_457,
      near_prefix_0_numeric_01096_457,
      near_prefix_0_numeric_01097_457,
      near_prefix_0_numeric_01098_457,
      near_prefix_0_numeric_01099_457,
      near_prefix_0_numeric_01100_457,
      near_prefix_0_numeric_01101_457,
      near_prefix_0_numeric_01102_457,
      near_prefix_0_numeric_01103_457,
      near_prefix_0_numeric_01104_457,
      near_prefix_0_numeric_01105_457,
      near_prefix_0_numeric_01106_457,
      near_prefix_0_numeric_01107_457,
      near_prefix_0_numeric_01108_457,
      near_prefix_0_numeric_01109_457,
      near_prefix_0_numeric_01110_457,
      near_prefix_0_numeric_01111_457,
      near_prefix_0_numeric_01112_457,
      near_prefix_0_numeric_01113_457,
      near_prefix_0_numeric_01114_457,
      near_prefix_0_numeric_01115_457, trivial⟩

theorem near_prefix_0_join_00064_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 = [2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00062_457,
      near_prefix_0_join_00063_457,
      near_prefix_0_numeric_01116_457,
      near_prefix_0_numeric_01117_457,
      near_prefix_0_numeric_01118_457,
      near_prefix_0_numeric_01119_457,
      near_prefix_0_numeric_01120_457,
      near_prefix_0_numeric_01121_457,
      near_prefix_0_numeric_01122_457,
      near_prefix_0_numeric_01123_457,
      near_prefix_0_numeric_01124_457,
      near_prefix_0_numeric_01125_457,
      near_prefix_0_numeric_01126_457, trivial⟩

#print axioms near_prefix_0_join_00064_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
