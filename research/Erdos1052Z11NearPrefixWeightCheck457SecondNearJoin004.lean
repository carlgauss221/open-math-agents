import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin000
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin001
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin002
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin003
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0049
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0050
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0051
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0052
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0053
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0054
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0055
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0056

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00020_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 = [2721148123422585257983, 3011361496229313396223, 4633559988187553595391, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 17520646718308761651703, 18505519322966204489971, 19606468684492554823507] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00019_457,
      near_prefix_2_numeric_00285_457,
      near_prefix_2_numeric_00286_457,
      near_prefix_2_numeric_00287_457,
      near_prefix_2_numeric_00288_457,
      near_prefix_2_numeric_00289_457,
      near_prefix_2_numeric_00290_457,
      near_prefix_2_numeric_00291_457,
      near_prefix_2_numeric_00292_457,
      near_prefix_2_numeric_00293_457,
      near_prefix_2_numeric_00294_457,
      near_prefix_2_numeric_00295_457, trivial⟩

theorem near_prefix_2_join_00021_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 = [3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847, 18505519322966204489971] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00296_457,
      near_prefix_2_numeric_00297_457,
      near_prefix_2_numeric_00298_457,
      near_prefix_2_numeric_00299_457,
      near_prefix_2_numeric_00300_457,
      near_prefix_2_numeric_00301_457,
      near_prefix_2_numeric_00302_457,
      near_prefix_2_numeric_00303_457,
      near_prefix_2_numeric_00304_457, trivial⟩

theorem near_prefix_2_join_00022_457 : nearPrefixAtFirstCheck457 57541523968855453 25364273089539473407 117845041088275939327 = true := by
  unfold nearPrefixAtFirstCheck457
  have hChoices : nearPrefixSecondChoices488 57541523968855453 25364273089539473407 117845041088275939327 = [1197513616878056488663, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00003_457,
      near_prefix_2_join_00005_457,
      near_prefix_2_join_00006_457,
      near_prefix_2_join_00007_457,
      near_prefix_2_join_00012_457,
      near_prefix_2_join_00015_457,
      near_prefix_2_join_00018_457,
      near_prefix_2_join_00020_457,
      near_prefix_2_join_00021_457,
      near_prefix_2_numeric_00305_457,
      near_prefix_2_numeric_00306_457,
      near_prefix_2_numeric_00307_457,
      near_prefix_2_numeric_00308_457,
      near_prefix_2_numeric_00309_457,
      near_prefix_2_numeric_00310_457,
      near_prefix_2_numeric_00311_457,
      near_prefix_2_numeric_00312_457,
      near_prefix_2_numeric_00313_457, trivial⟩

theorem near_prefix_2_join_00023_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 = [39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 156608692452209862791167, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 264999785091355018394623] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00314_457,
      near_prefix_2_numeric_00315_457,
      near_prefix_2_numeric_00316_457,
      near_prefix_2_numeric_00317_457,
      near_prefix_2_numeric_00318_457,
      near_prefix_2_numeric_00319_457,
      near_prefix_2_numeric_00320_457,
      near_prefix_2_numeric_00321_457,
      near_prefix_2_numeric_00322_457,
      near_prefix_2_numeric_00323_457,
      near_prefix_2_numeric_00324_457,
      near_prefix_2_numeric_00325_457,
      near_prefix_2_numeric_00326_457,
      near_prefix_2_numeric_00327_457, trivial⟩

theorem near_prefix_2_join_00024_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 = [1684930904856882839551, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00023_457,
      near_prefix_2_numeric_00328_457,
      near_prefix_2_numeric_00329_457,
      near_prefix_2_numeric_00330_457,
      near_prefix_2_numeric_00331_457,
      near_prefix_2_numeric_00332_457,
      near_prefix_2_numeric_00333_457,
      near_prefix_2_numeric_00334_457,
      near_prefix_2_numeric_00335_457,
      near_prefix_2_numeric_00336_457,
      near_prefix_2_numeric_00337_457,
      near_prefix_2_numeric_00338_457,
      near_prefix_2_numeric_00339_457,
      near_prefix_2_numeric_00340_457, trivial⟩

#print axioms near_prefix_2_join_00024_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
