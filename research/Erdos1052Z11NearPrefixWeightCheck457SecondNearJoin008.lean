import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin007
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0108
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0109
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0110
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0111
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0112
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0113
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0114
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0115
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0116

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00040_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 648147725985517666303 = [4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00039_457,
      near_prefix_2_numeric_00602_457,
      near_prefix_2_numeric_00603_457,
      near_prefix_2_numeric_00604_457,
      near_prefix_2_numeric_00605_457,
      near_prefix_2_numeric_00606_457,
      near_prefix_2_numeric_00607_457,
      near_prefix_2_numeric_00608_457,
      near_prefix_2_numeric_00609_457,
      near_prefix_2_numeric_00610_457,
      near_prefix_2_numeric_00611_457,
      near_prefix_2_numeric_00612_457,
      near_prefix_2_numeric_00613_457,
      near_prefix_2_numeric_00614_457,
      near_prefix_2_numeric_00615_457, trivial⟩

theorem near_prefix_2_join_00041_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 = [1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00617_457,
      near_prefix_2_numeric_00618_457,
      near_prefix_2_numeric_00619_457,
      near_prefix_2_numeric_00620_457,
      near_prefix_2_numeric_00621_457,
      near_prefix_2_numeric_00622_457,
      near_prefix_2_numeric_00623_457,
      near_prefix_2_numeric_00624_457,
      near_prefix_2_numeric_00625_457,
      near_prefix_2_numeric_00626_457,
      near_prefix_2_numeric_00627_457,
      near_prefix_2_numeric_00628_457,
      near_prefix_2_numeric_00629_457, trivial⟩

theorem near_prefix_2_join_00042_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 = [1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00630_457,
      near_prefix_2_numeric_00631_457,
      near_prefix_2_numeric_00632_457,
      near_prefix_2_numeric_00633_457,
      near_prefix_2_numeric_00634_457,
      near_prefix_2_numeric_00635_457,
      near_prefix_2_numeric_00636_457,
      near_prefix_2_numeric_00637_457,
      near_prefix_2_numeric_00638_457,
      near_prefix_2_numeric_00639_457,
      near_prefix_2_numeric_00640_457,
      near_prefix_2_numeric_00641_457, trivial⟩

theorem near_prefix_2_join_00043_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 = [574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00038_457,
      near_prefix_2_join_00040_457,
      near_prefix_2_numeric_00616_457,
      near_prefix_2_join_00041_457,
      near_prefix_2_join_00042_457,
      near_prefix_2_numeric_00642_457,
      near_prefix_2_numeric_00643_457,
      near_prefix_2_numeric_00644_457,
      near_prefix_2_numeric_00645_457,
      near_prefix_2_numeric_00646_457,
      near_prefix_2_numeric_00647_457,
      near_prefix_2_numeric_00648_457,
      near_prefix_2_numeric_00649_457,
      near_prefix_2_numeric_00650_457,
      near_prefix_2_numeric_00651_457,
      near_prefix_2_numeric_00652_457, trivial⟩

theorem near_prefix_2_join_00044_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 = [2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00654_457,
      near_prefix_2_numeric_00655_457,
      near_prefix_2_numeric_00656_457,
      near_prefix_2_numeric_00657_457,
      near_prefix_2_numeric_00658_457,
      near_prefix_2_numeric_00659_457,
      near_prefix_2_numeric_00660_457,
      near_prefix_2_numeric_00661_457,
      near_prefix_2_numeric_00662_457,
      near_prefix_2_numeric_00663_457,
      near_prefix_2_numeric_00664_457,
      near_prefix_2_numeric_00665_457, trivial⟩

#print axioms near_prefix_2_join_00044_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
