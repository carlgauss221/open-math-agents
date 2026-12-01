import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin004
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin005
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin006
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0089
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0090
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0091
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0092
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0093
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0094
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0095
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0096
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0097
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0098
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0099
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0100
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0101
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0102
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0103
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0104
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0105
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0106
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0107

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixWeight488)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00035_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 = [648147725985517666303, 921302829984080986111, 942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00484_457,
      near_prefix_2_numeric_00485_457,
      near_prefix_2_numeric_00486_457,
      near_prefix_2_numeric_00487_457,
      near_prefix_2_numeric_00488_457,
      near_prefix_2_numeric_00489_457,
      near_prefix_2_numeric_00490_457,
      near_prefix_2_numeric_00491_457,
      near_prefix_2_numeric_00492_457,
      near_prefix_2_numeric_00493_457,
      near_prefix_2_numeric_00494_457,
      near_prefix_2_numeric_00495_457, trivial⟩

theorem near_prefix_2_join_00036_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 = [891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00496_457,
      near_prefix_2_numeric_00497_457,
      near_prefix_2_numeric_00498_457,
      near_prefix_2_numeric_00499_457,
      near_prefix_2_numeric_00500_457,
      near_prefix_2_numeric_00501_457,
      near_prefix_2_numeric_00502_457,
      near_prefix_2_numeric_00503_457,
      near_prefix_2_numeric_00504_457,
      near_prefix_2_numeric_00505_457,
      near_prefix_2_numeric_00506_457,
      near_prefix_2_numeric_00507_457,
      near_prefix_2_numeric_00508_457,
      near_prefix_2_numeric_00509_457,
      near_prefix_2_numeric_00510_457,
      near_prefix_2_numeric_00511_457, trivial⟩

theorem near_prefix_2_join_00037_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 177917354031751407391 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 177917354031751407391 = [314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00024_457,
      near_prefix_2_join_00025_457,
      near_prefix_2_join_00030_457,
      near_prefix_2_join_00031_457,
      near_prefix_2_join_00032_457,
      near_prefix_2_join_00034_457,
      near_prefix_2_join_00035_457,
      near_prefix_2_join_00036_457,
      near_prefix_2_numeric_00512_457,
      near_prefix_2_numeric_00513_457,
      near_prefix_2_numeric_00514_457,
      near_prefix_2_numeric_00515_457,
      near_prefix_2_numeric_00516_457,
      near_prefix_2_numeric_00517_457,
      near_prefix_2_numeric_00518_457,
      near_prefix_2_numeric_00519_457,
      near_prefix_2_numeric_00520_457,
      near_prefix_2_numeric_00521_457,
      near_prefix_2_numeric_00522_457,
      near_prefix_2_numeric_00523_457,
      near_prefix_2_numeric_00524_457,
      near_prefix_2_numeric_00525_457, trivial⟩

theorem near_prefix_2_join_00038_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 = [53917788955420250865421, 60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 114073671855294082177663, 114073999773451109268991, 156608692452209862791167, 165925815675259499577343, 241345950371531281301503, 264999785091355018394623, 313703467884924846486031, 407753232717003907530751, 415567061348713106505727, 456295952696918576534533] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00526_457,
      near_prefix_2_numeric_00527_457,
      near_prefix_2_numeric_00528_457,
      near_prefix_2_numeric_00529_457,
      near_prefix_2_numeric_00530_457,
      near_prefix_2_numeric_00531_457,
      near_prefix_2_numeric_00532_457,
      near_prefix_2_numeric_00533_457,
      near_prefix_2_numeric_00534_457,
      near_prefix_2_numeric_00535_457,
      near_prefix_2_numeric_00536_457,
      near_prefix_2_numeric_00537_457,
      near_prefix_2_numeric_00538_457,
      near_prefix_2_numeric_00539_457, trivial⟩

theorem near_prefix_2_join_00039_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 4633559988187553595391 = true := by
  unfold nearPrefixHeadCheck457
  have hVeto : nearPrefixVeto457 222800780807521697791 314422407899058274303 = false := by decide +kernel
  have hWeight : ([222800780807521697791, 314422407899058274303, 648147725985517666303, 4633559988187553595391].map nearPrefixWeight488).sum +
      nearPrefixWeight488 25364273089539473407 + 31 = 171 := by decide +kernel
  rewrite [hVeto, hWeight]
  refine near_prefix_late_check_of_choices_457 (veto := false) (fuel := 3)
    (k := 5) (prev := 4633559988187553595391) (R := (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791, 314422407899058274303, 648147725985517666303, 4633559988187553595391])) (acc := 171)
    (rows := [(627406935769849692972061,1,263), (627406998753661823172607,14,276), (658515961526949865406407,3,265), (663703262391977082609661,1,263), (728749472552481559764967,3,265), (742716643947270102843391,28,290), (742716644607516903211183,4,266), (753362440862735168443087,4,266), (770908455605585512674931,2,264), (785683723539058710806527,42,304), (791219425227363033347071,10,272), (809135113457220315153253,1,263), (836992449827293126197247,20,282), (855944496988117465063423,13,275), (884853459267654991628287,11,273), (885413500643748100440061,1,263), (1159193297435673647611903,15,277), (1176923785993362137022463,17,279), (1176923801435214492729343,21,283), (1184353236669837087358207,8,270), (1186191341455798014309631,8,270), (1254813997384964160260863,8,270), (1254813997507323646333951,10,272), (1327406542818340180588543,11,273), (1377791971544535448930687,7,269), (1571367446443149456510463,9,271), (1571367446443149456572173,1,263), (1571367447174874444857343,70,332), (1631012930868015630123007,19,281), (1686099172564303536038911,10,272), (1725364309386117604118881,1,263), (1725369245707127747109217,1,263), (1825183993901852376292147,2,264), (1886828195807397859555327,11,273), (1915688278889500021618687,11,273), (1995983545048621501322707,2,264), (1995983545048621501322743,3,265), (2160630238859330502701887,6,268), (2242643004939868120804147,2,264), (2242643034364510981495027,2,264), (2509627993847287801106431,12,274), (2650699191257238008233741,1,263), (2755583943089070897861373,1,263), (3059542147760114316681391,4,266), (3450738447869656377342463,9,271), (3541654002574992401758207,11,273), (3567284557698361578221791,5,267), (3650367991050600437972287,6,268), (3831376557779000043241471,40,302), (3991967090097243002645503,10,272), (4351706402159323605860023,3,265), (4485286009879736241608293,1,263), (4571237672707195751309311,13,275), (4571250749223168055967743,41,303), (4603458474050112194084863,19,281), (4744764790175243696918527,12,274), (4980041209378758845262643,2,264), (5019255987694575602150911,9,271), (5019255987694575602212687,4,266), (5019255989722787800875007,16,278), (5309626168607359317925183,6,268), (5488954748883709128637567,7,269)]) ?_ ?_
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
    exact ⟨near_prefix_2_numeric_00540_457,
      near_prefix_2_numeric_00541_457,
      near_prefix_2_numeric_00542_457,
      near_prefix_2_numeric_00543_457,
      near_prefix_2_numeric_00544_457,
      near_prefix_2_numeric_00545_457,
      near_prefix_2_numeric_00546_457,
      near_prefix_2_numeric_00547_457,
      near_prefix_2_numeric_00548_457,
      near_prefix_2_numeric_00549_457,
      near_prefix_2_numeric_00550_457,
      near_prefix_2_numeric_00551_457,
      near_prefix_2_numeric_00552_457,
      near_prefix_2_numeric_00553_457,
      near_prefix_2_numeric_00554_457,
      near_prefix_2_numeric_00555_457,
      near_prefix_2_numeric_00556_457,
      near_prefix_2_numeric_00557_457,
      near_prefix_2_numeric_00558_457,
      near_prefix_2_numeric_00559_457,
      near_prefix_2_numeric_00560_457,
      near_prefix_2_numeric_00561_457,
      near_prefix_2_numeric_00562_457,
      near_prefix_2_numeric_00563_457,
      near_prefix_2_numeric_00564_457,
      near_prefix_2_numeric_00565_457,
      near_prefix_2_numeric_00566_457,
      near_prefix_2_numeric_00567_457,
      near_prefix_2_numeric_00568_457,
      near_prefix_2_numeric_00569_457,
      near_prefix_2_numeric_00570_457,
      near_prefix_2_numeric_00571_457,
      near_prefix_2_numeric_00572_457,
      near_prefix_2_numeric_00573_457,
      near_prefix_2_numeric_00574_457,
      near_prefix_2_numeric_00575_457,
      near_prefix_2_numeric_00576_457,
      near_prefix_2_numeric_00577_457,
      near_prefix_2_numeric_00578_457,
      near_prefix_2_numeric_00579_457,
      near_prefix_2_numeric_00580_457,
      near_prefix_2_numeric_00581_457,
      near_prefix_2_numeric_00582_457,
      near_prefix_2_numeric_00583_457,
      near_prefix_2_numeric_00584_457,
      near_prefix_2_numeric_00585_457,
      near_prefix_2_numeric_00586_457,
      near_prefix_2_numeric_00587_457,
      near_prefix_2_numeric_00588_457,
      near_prefix_2_numeric_00589_457,
      near_prefix_2_numeric_00590_457,
      near_prefix_2_numeric_00591_457,
      near_prefix_2_numeric_00592_457,
      near_prefix_2_numeric_00593_457,
      near_prefix_2_numeric_00594_457,
      near_prefix_2_numeric_00595_457,
      near_prefix_2_numeric_00596_457,
      near_prefix_2_numeric_00597_457,
      near_prefix_2_numeric_00598_457,
      near_prefix_2_numeric_00599_457,
      near_prefix_2_numeric_00600_457,
      near_prefix_2_numeric_00601_457, trivial⟩

#print axioms near_prefix_2_join_00039_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
