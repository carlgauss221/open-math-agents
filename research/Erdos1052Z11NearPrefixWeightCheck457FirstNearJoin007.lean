import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0096
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0097
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0098
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0099
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0100
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0101
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0102
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0105
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0106
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0107
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0108
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0109

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00035_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 = [8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00557_457,
      near_prefix_0_numeric_00558_457,
      near_prefix_0_numeric_00559_457,
      near_prefix_0_numeric_00560_457,
      near_prefix_0_numeric_00561_457,
      near_prefix_0_numeric_00562_457,
      near_prefix_0_numeric_00563_457,
      near_prefix_0_numeric_00564_457,
      near_prefix_0_numeric_00565_457,
      near_prefix_0_numeric_00566_457,
      near_prefix_0_numeric_00567_457,
      near_prefix_0_numeric_00568_457,
      near_prefix_0_numeric_00569_457,
      near_prefix_0_numeric_00570_457, trivial⟩

theorem near_prefix_0_join_00036_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 = [8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00571_457,
      near_prefix_0_numeric_00572_457,
      near_prefix_0_numeric_00573_457,
      near_prefix_0_numeric_00574_457,
      near_prefix_0_numeric_00575_457,
      near_prefix_0_numeric_00576_457,
      near_prefix_0_numeric_00577_457,
      near_prefix_0_numeric_00578_457,
      near_prefix_0_numeric_00579_457,
      near_prefix_0_numeric_00580_457,
      near_prefix_0_numeric_00581_457,
      near_prefix_0_numeric_00582_457,
      near_prefix_0_numeric_00583_457,
      near_prefix_0_numeric_00584_457,
      near_prefix_0_numeric_00585_457,
      near_prefix_0_numeric_00586_457, trivial⟩

theorem near_prefix_0_join_00037_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 = [2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00588_457,
      near_prefix_0_numeric_00589_457,
      near_prefix_0_numeric_00590_457,
      near_prefix_0_numeric_00591_457,
      near_prefix_0_numeric_00592_457,
      near_prefix_0_numeric_00593_457,
      near_prefix_0_numeric_00594_457,
      near_prefix_0_numeric_00595_457,
      near_prefix_0_numeric_00596_457,
      near_prefix_0_numeric_00597_457,
      near_prefix_0_numeric_00598_457,
      near_prefix_0_numeric_00599_457,
      near_prefix_0_numeric_00600_457,
      near_prefix_0_numeric_00601_457, trivial⟩

theorem near_prefix_0_join_00038_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 = [1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00604_457,
      near_prefix_0_numeric_00605_457,
      near_prefix_0_numeric_00606_457,
      near_prefix_0_numeric_00607_457,
      near_prefix_0_numeric_00608_457,
      near_prefix_0_numeric_00609_457,
      near_prefix_0_numeric_00610_457,
      near_prefix_0_numeric_00611_457,
      near_prefix_0_numeric_00612_457,
      near_prefix_0_numeric_00613_457,
      near_prefix_0_numeric_00614_457,
      near_prefix_0_numeric_00615_457,
      near_prefix_0_numeric_00616_457,
      near_prefix_0_numeric_00617_457,
      near_prefix_0_numeric_00618_457, trivial⟩

theorem near_prefix_0_join_00039_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 = [1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00619_457,
      near_prefix_0_numeric_00620_457,
      near_prefix_0_numeric_00621_457,
      near_prefix_0_numeric_00622_457,
      near_prefix_0_numeric_00623_457,
      near_prefix_0_numeric_00624_457,
      near_prefix_0_numeric_00625_457,
      near_prefix_0_numeric_00626_457,
      near_prefix_0_numeric_00627_457,
      near_prefix_0_numeric_00628_457,
      near_prefix_0_numeric_00629_457,
      near_prefix_0_numeric_00630_457,
      near_prefix_0_numeric_00631_457,
      near_prefix_0_numeric_00632_457, trivial⟩

#print axioms near_prefix_0_join_00039_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
