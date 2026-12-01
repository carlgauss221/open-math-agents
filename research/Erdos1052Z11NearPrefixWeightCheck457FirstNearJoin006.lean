import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0084
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0085
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0086
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0087
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0088
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0089
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0090
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0091
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0092
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0093
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0094
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0095

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00030_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 = [30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 107835577906855462346497, 114073671855294082177663, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 264999785091355018394623] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00478_457,
      near_prefix_0_numeric_00479_457,
      near_prefix_0_numeric_00480_457,
      near_prefix_0_numeric_00481_457,
      near_prefix_0_numeric_00482_457,
      near_prefix_0_numeric_00483_457,
      near_prefix_0_numeric_00484_457,
      near_prefix_0_numeric_00485_457,
      near_prefix_0_numeric_00486_457,
      near_prefix_0_numeric_00487_457,
      near_prefix_0_numeric_00488_457,
      near_prefix_0_numeric_00489_457,
      near_prefix_0_numeric_00490_457,
      near_prefix_0_numeric_00491_457,
      near_prefix_0_numeric_00492_457,
      near_prefix_0_numeric_00493_457, trivial⟩

theorem near_prefix_0_join_00031_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 = [1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00030_457,
      near_prefix_0_numeric_00494_457,
      near_prefix_0_numeric_00495_457,
      near_prefix_0_numeric_00496_457,
      near_prefix_0_numeric_00497_457,
      near_prefix_0_numeric_00498_457,
      near_prefix_0_numeric_00499_457,
      near_prefix_0_numeric_00500_457,
      near_prefix_0_numeric_00501_457,
      near_prefix_0_numeric_00502_457,
      near_prefix_0_numeric_00503_457,
      near_prefix_0_numeric_00504_457,
      near_prefix_0_numeric_00505_457,
      near_prefix_0_numeric_00506_457,
      near_prefix_0_numeric_00507_457,
      near_prefix_0_numeric_00508_457, trivial⟩

theorem near_prefix_0_join_00032_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 = [1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00509_457,
      near_prefix_0_numeric_00510_457,
      near_prefix_0_numeric_00511_457,
      near_prefix_0_numeric_00512_457,
      near_prefix_0_numeric_00513_457,
      near_prefix_0_numeric_00514_457,
      near_prefix_0_numeric_00515_457,
      near_prefix_0_numeric_00516_457,
      near_prefix_0_numeric_00517_457,
      near_prefix_0_numeric_00518_457,
      near_prefix_0_numeric_00519_457,
      near_prefix_0_numeric_00520_457,
      near_prefix_0_numeric_00521_457,
      near_prefix_0_numeric_00522_457,
      near_prefix_0_numeric_00523_457,
      near_prefix_0_numeric_00524_457,
      near_prefix_0_numeric_00525_457, trivial⟩

theorem near_prefix_0_join_00033_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 = [87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 264999785091355018394623, 407753232717003907530751, 415567061348713106505727, 442706750321874050220031, 456295952696918576534533, 540157559966330609481727, 560660694985880372854783, 658515961526949865406407] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00526_457,
      near_prefix_0_numeric_00527_457,
      near_prefix_0_numeric_00528_457,
      near_prefix_0_numeric_00529_457,
      near_prefix_0_numeric_00530_457,
      near_prefix_0_numeric_00531_457,
      near_prefix_0_numeric_00532_457,
      near_prefix_0_numeric_00533_457,
      near_prefix_0_numeric_00534_457,
      near_prefix_0_numeric_00535_457,
      near_prefix_0_numeric_00536_457,
      near_prefix_0_numeric_00537_457,
      near_prefix_0_numeric_00538_457,
      near_prefix_0_numeric_00539_457,
      near_prefix_0_numeric_00540_457,
      near_prefix_0_numeric_00541_457,
      near_prefix_0_numeric_00542_457, trivial⟩

theorem near_prefix_0_join_00034_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 = [9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00543_457,
      near_prefix_0_numeric_00544_457,
      near_prefix_0_numeric_00545_457,
      near_prefix_0_numeric_00546_457,
      near_prefix_0_numeric_00547_457,
      near_prefix_0_numeric_00548_457,
      near_prefix_0_numeric_00549_457,
      near_prefix_0_numeric_00550_457,
      near_prefix_0_numeric_00551_457,
      near_prefix_0_numeric_00552_457,
      near_prefix_0_numeric_00553_457,
      near_prefix_0_numeric_00554_457,
      near_prefix_0_numeric_00555_457,
      near_prefix_0_numeric_00556_457, trivial⟩

#print axioms near_prefix_0_join_00034_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
