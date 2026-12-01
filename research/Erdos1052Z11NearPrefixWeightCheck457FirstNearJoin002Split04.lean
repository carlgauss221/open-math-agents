import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0044
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0045
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0046

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00014_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 = true := by
  unfold nearPrefixAtThirdCheck457
  have hChoices : nearPrefixFourthChoices488 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 4380161736887551497871 = [8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543, 35041293895100411982967, 39212932150208625594367, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00228_457,
      near_prefix_0_numeric_00229_457,
      near_prefix_0_numeric_00230_457,
      near_prefix_0_numeric_00231_457,
      near_prefix_0_numeric_00232_457,
      near_prefix_0_numeric_00233_457,
      near_prefix_0_numeric_00234_457,
      near_prefix_0_numeric_00235_457,
      near_prefix_0_numeric_00236_457,
      near_prefix_0_numeric_00237_457,
      near_prefix_0_numeric_00238_457,
      near_prefix_0_numeric_00239_457,
      near_prefix_0_numeric_00240_457,
      near_prefix_0_numeric_00241_457,
      near_prefix_0_numeric_00242_457, trivial⟩

#print axioms near_prefix_0_join_00014_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
