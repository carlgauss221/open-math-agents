import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0031
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0032
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0033
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0034

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00011_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 = [4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00144_457,
      near_prefix_0_numeric_00145_457,
      near_prefix_0_numeric_00146_457,
      near_prefix_0_numeric_00147_457,
      near_prefix_0_numeric_00148_457,
      near_prefix_0_numeric_00149_457,
      near_prefix_0_numeric_00150_457,
      near_prefix_0_numeric_00151_457,
      near_prefix_0_numeric_00152_457,
      near_prefix_0_numeric_00153_457,
      near_prefix_0_numeric_00154_457,
      near_prefix_0_numeric_00155_457,
      near_prefix_0_numeric_00156_457,
      near_prefix_0_numeric_00157_457, trivial⟩

#print axioms near_prefix_0_join_00011_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
