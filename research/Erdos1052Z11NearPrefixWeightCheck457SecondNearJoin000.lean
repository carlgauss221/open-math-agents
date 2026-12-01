import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0000
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0001
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0002
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0003
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0004
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0005
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0006
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0007
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0008
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0009
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0010

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00000_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 = [165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 415567061348713106505727, 442706750321874050220031, 540157559966330609481727, 593095678509320931910591, 658515961526949865406407, 742716643947270102843391, 785683723539058710806527, 836992449827293126197247, 1176923785993362137022463, 1176923801435214492729343, 1184353236669837087358207, 1254813997384964160260863, 1377791971544535448930687, 1571367446443149456510463, 1571367447174874444857343] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00000_457,
      near_prefix_2_numeric_00001_457,
      near_prefix_2_numeric_00002_457,
      near_prefix_2_numeric_00003_457,
      near_prefix_2_numeric_00004_457,
      near_prefix_2_numeric_00005_457,
      near_prefix_2_numeric_00006_457,
      near_prefix_2_numeric_00007_457,
      near_prefix_2_numeric_00008_457,
      near_prefix_2_numeric_00009_457,
      near_prefix_2_numeric_00010_457,
      near_prefix_2_numeric_00011_457,
      near_prefix_2_numeric_00012_457,
      near_prefix_2_numeric_00013_457,
      near_prefix_2_numeric_00014_457,
      near_prefix_2_numeric_00015_457,
      near_prefix_2_numeric_00016_457,
      near_prefix_2_numeric_00017_457, trivial⟩

theorem near_prefix_2_join_00001_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 = [96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 415567061348713106505727, 442706750321874050220031, 540157559966330609481727] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00019_457,
      near_prefix_2_numeric_00020_457,
      near_prefix_2_numeric_00021_457,
      near_prefix_2_numeric_00022_457,
      near_prefix_2_numeric_00023_457,
      near_prefix_2_numeric_00024_457,
      near_prefix_2_numeric_00025_457,
      near_prefix_2_numeric_00026_457,
      near_prefix_2_numeric_00027_457, trivial⟩

theorem near_prefix_2_join_00002_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 = [96363567882850084585471, 101141889185838745468927, 114073671855294082177663, 156608692452209862791167, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 415567061348713106505727, 442706750321874050220031, 540157559966330609481727] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00028_457,
      near_prefix_2_numeric_00029_457,
      near_prefix_2_numeric_00030_457,
      near_prefix_2_numeric_00031_457,
      near_prefix_2_numeric_00032_457,
      near_prefix_2_numeric_00033_457,
      near_prefix_2_numeric_00034_457,
      near_prefix_2_numeric_00035_457,
      near_prefix_2_numeric_00036_457,
      near_prefix_2_numeric_00037_457, trivial⟩

theorem near_prefix_2_join_00003_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 = [9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 96363567882850084585471, 101141889185838745468927] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_join_00000_457,
      near_prefix_2_numeric_00018_457,
      near_prefix_2_join_00001_457,
      near_prefix_2_join_00002_457,
      near_prefix_2_numeric_00038_457,
      near_prefix_2_numeric_00039_457,
      near_prefix_2_numeric_00040_457,
      near_prefix_2_numeric_00041_457,
      near_prefix_2_numeric_00042_457,
      near_prefix_2_numeric_00043_457,
      near_prefix_2_numeric_00044_457,
      near_prefix_2_numeric_00045_457,
      near_prefix_2_numeric_00046_457,
      near_prefix_2_numeric_00047_457, trivial⟩

theorem near_prefix_2_join_00004_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 8439961874473915773151 = [10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00049_457,
      near_prefix_2_numeric_00050_457,
      near_prefix_2_numeric_00051_457,
      near_prefix_2_numeric_00052_457,
      near_prefix_2_numeric_00053_457,
      near_prefix_2_numeric_00054_457,
      near_prefix_2_numeric_00055_457,
      near_prefix_2_numeric_00056_457,
      near_prefix_2_numeric_00057_457,
      near_prefix_2_numeric_00058_457,
      near_prefix_2_numeric_00059_457,
      near_prefix_2_numeric_00060_457,
      near_prefix_2_numeric_00061_457,
      near_prefix_2_numeric_00062_457, trivial⟩

#print axioms near_prefix_2_join_00004_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
