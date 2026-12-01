import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin002
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0037
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0039
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0040
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0041
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0042
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0043
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0044
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0045
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0046
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0047
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0048
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0049

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00015_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 = [3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00013_457,
      near_prefix_2_numeric_00215_457,
      near_prefix_2_join_00014_457,
      near_prefix_2_numeric_00229_457,
      near_prefix_2_numeric_00230_457,
      near_prefix_2_numeric_00231_457,
      near_prefix_2_numeric_00232_457,
      near_prefix_2_numeric_00233_457,
      near_prefix_2_numeric_00234_457,
      near_prefix_2_numeric_00235_457,
      near_prefix_2_numeric_00236_457,
      near_prefix_2_numeric_00237_457,
      near_prefix_2_numeric_00238_457, trivial⟩

theorem near_prefix_2_join_00016_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 = [18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167, 96363567882850084585471] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00239_457,
      near_prefix_2_numeric_00240_457,
      near_prefix_2_numeric_00241_457,
      near_prefix_2_numeric_00242_457,
      near_prefix_2_numeric_00243_457,
      near_prefix_2_numeric_00244_457,
      near_prefix_2_numeric_00245_457,
      near_prefix_2_numeric_00246_457,
      near_prefix_2_numeric_00247_457,
      near_prefix_2_numeric_00248_457, trivial⟩

theorem near_prefix_2_join_00017_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 3011361496229313396223 = [9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00249_457,
      near_prefix_2_numeric_00250_457,
      near_prefix_2_numeric_00251_457,
      near_prefix_2_numeric_00252_457,
      near_prefix_2_numeric_00253_457,
      near_prefix_2_numeric_00254_457,
      near_prefix_2_numeric_00255_457,
      near_prefix_2_numeric_00256_457,
      near_prefix_2_numeric_00257_457,
      near_prefix_2_numeric_00258_457,
      near_prefix_2_numeric_00259_457,
      near_prefix_2_numeric_00260_457,
      near_prefix_2_numeric_00261_457, trivial⟩

theorem near_prefix_2_join_00018_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 1994594657339799240703 = [2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00016_457,
      near_prefix_2_join_00017_457,
      near_prefix_2_numeric_00262_457,
      near_prefix_2_numeric_00263_457,
      near_prefix_2_numeric_00264_457,
      near_prefix_2_numeric_00265_457,
      near_prefix_2_numeric_00266_457,
      near_prefix_2_numeric_00267_457,
      near_prefix_2_numeric_00268_457,
      near_prefix_2_numeric_00269_457,
      near_prefix_2_numeric_00270_457,
      near_prefix_2_numeric_00271_457,
      near_prefix_2_numeric_00272_457, trivial⟩

theorem near_prefix_2_join_00019_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 = [8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847, 17520646718308761651703, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842632128360292351, 52312028114205820387327] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00273_457,
      near_prefix_2_numeric_00274_457,
      near_prefix_2_numeric_00275_457,
      near_prefix_2_numeric_00276_457,
      near_prefix_2_numeric_00277_457,
      near_prefix_2_numeric_00278_457,
      near_prefix_2_numeric_00279_457,
      near_prefix_2_numeric_00280_457,
      near_prefix_2_numeric_00281_457,
      near_prefix_2_numeric_00282_457,
      near_prefix_2_numeric_00283_457,
      near_prefix_2_numeric_00284_457, trivial⟩

#print axioms near_prefix_2_join_00019_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
