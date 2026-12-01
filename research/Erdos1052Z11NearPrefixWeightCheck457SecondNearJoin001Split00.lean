import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondNearJoin000
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0008
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0010
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0011
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0012

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00005_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 1371287748987116736511 = [6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 27869410607018449829887, 39212932150208625594367, 43881208024350580539391, 45546842034530097485311, 45546842632128360292351] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00048_457,
      near_prefix_2_join_00004_457,
      near_prefix_2_numeric_00063_457,
      near_prefix_2_numeric_00064_457,
      near_prefix_2_numeric_00065_457,
      near_prefix_2_numeric_00066_457,
      near_prefix_2_numeric_00067_457,
      near_prefix_2_numeric_00068_457,
      near_prefix_2_numeric_00069_457,
      near_prefix_2_numeric_00070_457,
      near_prefix_2_numeric_00071_457,
      near_prefix_2_numeric_00072_457, trivial⟩

#print axioms near_prefix_2_join_00005_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
