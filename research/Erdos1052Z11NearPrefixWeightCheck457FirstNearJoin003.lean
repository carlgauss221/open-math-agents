import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin002
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0046
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0047
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0048
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0049
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0050
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0051
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0052
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0053
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0054
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0055
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0056
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0057

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00015_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4633559988187553595391 = [8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00243_457,
      near_prefix_0_numeric_00244_457,
      near_prefix_0_numeric_00245_457,
      near_prefix_0_numeric_00246_457,
      near_prefix_0_numeric_00247_457,
      near_prefix_0_numeric_00248_457,
      near_prefix_0_numeric_00249_457,
      near_prefix_0_numeric_00250_457,
      near_prefix_0_numeric_00251_457,
      near_prefix_0_numeric_00252_457,
      near_prefix_0_numeric_00253_457,
      near_prefix_0_numeric_00254_457,
      near_prefix_0_numeric_00255_457,
      near_prefix_0_numeric_00256_457,
      near_prefix_0_numeric_00257_457, trivial⟩

theorem near_prefix_0_join_00016_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 = [3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00013_457,
      near_prefix_0_join_00014_457,
      near_prefix_0_join_00015_457,
      near_prefix_0_numeric_00258_457,
      near_prefix_0_numeric_00259_457,
      near_prefix_0_numeric_00260_457,
      near_prefix_0_numeric_00261_457,
      near_prefix_0_numeric_00262_457,
      near_prefix_0_numeric_00263_457,
      near_prefix_0_numeric_00264_457,
      near_prefix_0_numeric_00265_457,
      near_prefix_0_numeric_00266_457,
      near_prefix_0_numeric_00267_457,
      near_prefix_0_numeric_00268_457,
      near_prefix_0_numeric_00269_457, trivial⟩

theorem near_prefix_0_join_00017_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 3011361496229313396223 = [39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343, 241345950371531281301503, 264999785091355018394623, 296547835363798594927867] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00270_457,
      near_prefix_0_numeric_00271_457,
      near_prefix_0_numeric_00272_457,
      near_prefix_0_numeric_00273_457,
      near_prefix_0_numeric_00274_457,
      near_prefix_0_numeric_00275_457,
      near_prefix_0_numeric_00276_457,
      near_prefix_0_numeric_00277_457,
      near_prefix_0_numeric_00278_457,
      near_prefix_0_numeric_00279_457,
      near_prefix_0_numeric_00280_457,
      near_prefix_0_numeric_00281_457,
      near_prefix_0_numeric_00282_457,
      near_prefix_0_numeric_00283_457, trivial⟩

theorem near_prefix_0_join_00018_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 4633559988187553595391 = [8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 60336654983836014215167] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00285_457,
      near_prefix_0_numeric_00286_457,
      near_prefix_0_numeric_00287_457,
      near_prefix_0_numeric_00288_457,
      near_prefix_0_numeric_00289_457,
      near_prefix_0_numeric_00290_457,
      near_prefix_0_numeric_00291_457,
      near_prefix_0_numeric_00292_457,
      near_prefix_0_numeric_00293_457,
      near_prefix_0_numeric_00294_457,
      near_prefix_0_numeric_00295_457,
      near_prefix_0_numeric_00296_457,
      near_prefix_0_numeric_00297_457,
      near_prefix_0_numeric_00298_457, trivial⟩

theorem near_prefix_0_join_00019_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 = [3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00017_457,
      near_prefix_0_numeric_00284_457,
      near_prefix_0_join_00018_457,
      near_prefix_0_numeric_00299_457,
      near_prefix_0_numeric_00300_457,
      near_prefix_0_numeric_00301_457,
      near_prefix_0_numeric_00302_457,
      near_prefix_0_numeric_00303_457,
      near_prefix_0_numeric_00304_457,
      near_prefix_0_numeric_00305_457,
      near_prefix_0_numeric_00306_457,
      near_prefix_0_numeric_00307_457,
      near_prefix_0_numeric_00308_457,
      near_prefix_0_numeric_00309_457, trivial⟩

#print axioms near_prefix_0_join_00019_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
