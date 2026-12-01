import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin000
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0015
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0016
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0017
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0018
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0019
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0020
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0021
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0022
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0023
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0024
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0025
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0026
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0027
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0028
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0029

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00005_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 = [165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 296547835363798594927867, 331851635704416170934271, 415567061348713106505727, 442706750321874050220031, 540157559966330609481727, 627406998753661823172607, 658515961526949865406407, 742716643947270102843391, 836992449827293126197247, 1176923785993362137022463, 1176923801435214492729343, 1184353236669837087358207, 1377791971544535448930687, 1571367446443149456510463, 1571367447174874444857343] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00062_457,
      near_prefix_0_numeric_00063_457,
      near_prefix_0_numeric_00064_457,
      near_prefix_0_numeric_00065_457,
      near_prefix_0_numeric_00066_457,
      near_prefix_0_numeric_00067_457,
      near_prefix_0_numeric_00068_457,
      near_prefix_0_numeric_00069_457,
      near_prefix_0_numeric_00070_457,
      near_prefix_0_numeric_00071_457,
      near_prefix_0_numeric_00072_457,
      near_prefix_0_numeric_00073_457,
      near_prefix_0_numeric_00074_457,
      near_prefix_0_numeric_00075_457,
      near_prefix_0_numeric_00076_457,
      near_prefix_0_numeric_00077_457,
      near_prefix_0_numeric_00078_457,
      near_prefix_0_numeric_00079_457, trivial⟩

theorem near_prefix_0_join_00006_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 = [96363567882850084585471, 101141889185838745468927, 107835577906855462346497, 114073671855294082177663, 148273919618275713844207, 165925815675259499577343, 228147346695684972445471, 241345950371531281301503, 296547835363798594927867, 331851635704416170934271, 415567061348713106505727, 442706750321874050220031, 540157559966330609481727] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00081_457,
      near_prefix_0_numeric_00082_457,
      near_prefix_0_numeric_00083_457,
      near_prefix_0_numeric_00084_457,
      near_prefix_0_numeric_00085_457,
      near_prefix_0_numeric_00086_457,
      near_prefix_0_numeric_00087_457,
      near_prefix_0_numeric_00088_457,
      near_prefix_0_numeric_00089_457,
      near_prefix_0_numeric_00090_457,
      near_prefix_0_numeric_00091_457,
      near_prefix_0_numeric_00092_457,
      near_prefix_0_numeric_00093_457, trivial⟩

theorem near_prefix_0_join_00007_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 = [9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 96363567882850084585471, 101141889185838745468927] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_join_00004_457,
      near_prefix_0_join_00005_457,
      near_prefix_0_numeric_00080_457,
      near_prefix_0_join_00006_457,
      near_prefix_0_numeric_00094_457,
      near_prefix_0_numeric_00095_457,
      near_prefix_0_numeric_00096_457,
      near_prefix_0_numeric_00097_457,
      near_prefix_0_numeric_00098_457,
      near_prefix_0_numeric_00099_457,
      near_prefix_0_numeric_00100_457,
      near_prefix_0_numeric_00101_457,
      near_prefix_0_numeric_00102_457,
      near_prefix_0_numeric_00103_457,
      near_prefix_0_numeric_00104_457, trivial⟩

theorem near_prefix_0_join_00008_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 = [6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00105_457,
      near_prefix_0_numeric_00106_457,
      near_prefix_0_numeric_00107_457,
      near_prefix_0_numeric_00108_457,
      near_prefix_0_numeric_00109_457,
      near_prefix_0_numeric_00110_457,
      near_prefix_0_numeric_00111_457,
      near_prefix_0_numeric_00112_457,
      near_prefix_0_numeric_00113_457,
      near_prefix_0_numeric_00114_457,
      near_prefix_0_numeric_00115_457,
      near_prefix_0_numeric_00116_457,
      near_prefix_0_numeric_00117_457, trivial⟩

theorem near_prefix_0_join_00009_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 = [13479447061990845223993, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327, 60336654983836014215167, 87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 114073671855294082177663] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00119_457,
      near_prefix_0_numeric_00120_457,
      near_prefix_0_numeric_00121_457,
      near_prefix_0_numeric_00122_457,
      near_prefix_0_numeric_00123_457,
      near_prefix_0_numeric_00124_457,
      near_prefix_0_numeric_00125_457,
      near_prefix_0_numeric_00126_457,
      near_prefix_0_numeric_00127_457,
      near_prefix_0_numeric_00128_457,
      near_prefix_0_numeric_00129_457,
      near_prefix_0_numeric_00130_457,
      near_prefix_0_numeric_00131_457,
      near_prefix_0_numeric_00132_457, trivial⟩

#print axioms near_prefix_0_join_00009_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
