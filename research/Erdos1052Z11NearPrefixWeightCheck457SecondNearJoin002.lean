import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin001
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0027
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0028
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0029
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0030
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0031
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0032
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0033
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0034
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0035
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0036
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0037
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0038
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0039

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00010_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 = [8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 35041293895100411982967, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00164_457,
      near_prefix_2_numeric_00165_457,
      near_prefix_2_numeric_00166_457,
      near_prefix_2_numeric_00167_457,
      near_prefix_2_numeric_00168_457,
      near_prefix_2_numeric_00169_457,
      near_prefix_2_numeric_00170_457,
      near_prefix_2_numeric_00171_457,
      near_prefix_2_numeric_00172_457,
      near_prefix_2_numeric_00173_457,
      near_prefix_2_numeric_00174_457,
      near_prefix_2_numeric_00175_457,
      near_prefix_2_numeric_00176_457,
      near_prefix_2_numeric_00177_457, trivial⟩

theorem near_prefix_2_join_00011_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 = [8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00178_457,
      near_prefix_2_numeric_00179_457,
      near_prefix_2_numeric_00180_457,
      near_prefix_2_numeric_00181_457,
      near_prefix_2_numeric_00182_457,
      near_prefix_2_numeric_00183_457,
      near_prefix_2_numeric_00184_457,
      near_prefix_2_numeric_00185_457,
      near_prefix_2_numeric_00186_457,
      near_prefix_2_numeric_00187_457,
      near_prefix_2_numeric_00188_457,
      near_prefix_2_numeric_00189_457,
      near_prefix_2_numeric_00190_457,
      near_prefix_2_numeric_00191_457, trivial⟩

theorem near_prefix_2_join_00012_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 1684930904856882839551 = [3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00009_457,
      near_prefix_2_join_00010_457,
      near_prefix_2_join_00011_457,
      near_prefix_2_numeric_00192_457,
      near_prefix_2_numeric_00193_457,
      near_prefix_2_numeric_00194_457,
      near_prefix_2_numeric_00195_457,
      near_prefix_2_numeric_00196_457,
      near_prefix_2_numeric_00197_457,
      near_prefix_2_numeric_00198_457,
      near_prefix_2_numeric_00199_457,
      near_prefix_2_numeric_00200_457,
      near_prefix_2_numeric_00201_457, trivial⟩

theorem near_prefix_2_join_00013_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 = [39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 156608692452209862791167, 165925815675259499577343, 241345950371531281301503, 264999785091355018394623] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00202_457,
      near_prefix_2_numeric_00203_457,
      near_prefix_2_numeric_00204_457,
      near_prefix_2_numeric_00205_457,
      near_prefix_2_numeric_00206_457,
      near_prefix_2_numeric_00207_457,
      near_prefix_2_numeric_00208_457,
      near_prefix_2_numeric_00209_457,
      near_prefix_2_numeric_00210_457,
      near_prefix_2_numeric_00211_457,
      near_prefix_2_numeric_00212_457,
      near_prefix_2_numeric_00213_457,
      near_prefix_2_numeric_00214_457, trivial⟩

theorem near_prefix_2_join_00014_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 = [8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00216_457,
      near_prefix_2_numeric_00217_457,
      near_prefix_2_numeric_00218_457,
      near_prefix_2_numeric_00219_457,
      near_prefix_2_numeric_00220_457,
      near_prefix_2_numeric_00221_457,
      near_prefix_2_numeric_00222_457,
      near_prefix_2_numeric_00223_457,
      near_prefix_2_numeric_00224_457,
      near_prefix_2_numeric_00225_457,
      near_prefix_2_numeric_00226_457,
      near_prefix_2_numeric_00227_457,
      near_prefix_2_numeric_00228_457, trivial⟩

#print axioms near_prefix_2_join_00014_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
