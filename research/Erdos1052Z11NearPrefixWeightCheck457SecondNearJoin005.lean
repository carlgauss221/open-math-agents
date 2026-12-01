import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0057
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0058
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0060
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0061
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0062
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0063
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0064
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0065
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0066
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0067
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0068
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0072
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0073
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0074

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00025_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 = [1197513616878056488663, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00341_457,
      near_prefix_2_numeric_00342_457,
      near_prefix_2_numeric_00343_457,
      near_prefix_2_numeric_00344_457,
      near_prefix_2_numeric_00345_457,
      near_prefix_2_numeric_00346_457,
      near_prefix_2_numeric_00347_457,
      near_prefix_2_numeric_00348_457,
      near_prefix_2_numeric_00349_457,
      near_prefix_2_numeric_00350_457,
      near_prefix_2_numeric_00351_457,
      near_prefix_2_numeric_00352_457,
      near_prefix_2_numeric_00353_457,
      near_prefix_2_numeric_00354_457,
      near_prefix_2_numeric_00355_457,
      near_prefix_2_numeric_00356_457, trivial⟩

theorem near_prefix_2_join_00026_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 = [9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00358_457,
      near_prefix_2_numeric_00359_457,
      near_prefix_2_numeric_00360_457,
      near_prefix_2_numeric_00361_457,
      near_prefix_2_numeric_00362_457,
      near_prefix_2_numeric_00363_457,
      near_prefix_2_numeric_00364_457,
      near_prefix_2_numeric_00365_457,
      near_prefix_2_numeric_00366_457,
      near_prefix_2_numeric_00367_457,
      near_prefix_2_numeric_00368_457,
      near_prefix_2_numeric_00369_457,
      near_prefix_2_numeric_00370_457, trivial⟩

theorem near_prefix_2_join_00027_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 = [8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00371_457,
      near_prefix_2_numeric_00372_457,
      near_prefix_2_numeric_00373_457,
      near_prefix_2_numeric_00374_457,
      near_prefix_2_numeric_00375_457,
      near_prefix_2_numeric_00376_457,
      near_prefix_2_numeric_00377_457,
      near_prefix_2_numeric_00378_457,
      near_prefix_2_numeric_00379_457,
      near_prefix_2_numeric_00380_457,
      near_prefix_2_numeric_00381_457,
      near_prefix_2_numeric_00382_457,
      near_prefix_2_numeric_00383_457, trivial⟩

theorem near_prefix_2_join_00028_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 = [8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00384_457,
      near_prefix_2_numeric_00385_457,
      near_prefix_2_numeric_00386_457,
      near_prefix_2_numeric_00387_457,
      near_prefix_2_numeric_00388_457,
      near_prefix_2_numeric_00389_457,
      near_prefix_2_numeric_00390_457,
      near_prefix_2_numeric_00391_457,
      near_prefix_2_numeric_00392_457,
      near_prefix_2_numeric_00393_457,
      near_prefix_2_numeric_00394_457,
      near_prefix_2_numeric_00395_457,
      near_prefix_2_numeric_00396_457,
      near_prefix_2_numeric_00397_457,
      near_prefix_2_numeric_00398_457, trivial⟩

theorem near_prefix_2_join_00029_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 = [1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00403_457,
      near_prefix_2_numeric_00404_457,
      near_prefix_2_numeric_00405_457,
      near_prefix_2_numeric_00406_457,
      near_prefix_2_numeric_00407_457,
      near_prefix_2_numeric_00408_457,
      near_prefix_2_numeric_00409_457,
      near_prefix_2_numeric_00410_457,
      near_prefix_2_numeric_00411_457,
      near_prefix_2_numeric_00412_457,
      near_prefix_2_numeric_00413_457,
      near_prefix_2_numeric_00414_457,
      near_prefix_2_numeric_00415_457, trivial⟩

#print axioms near_prefix_2_join_00029_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
