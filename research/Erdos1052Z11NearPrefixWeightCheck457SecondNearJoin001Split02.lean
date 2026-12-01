import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0015
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0016
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0017
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0018

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00007_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 1545350439897193424527 = [4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00084_457,
      near_prefix_2_numeric_00085_457,
      near_prefix_2_numeric_00086_457,
      near_prefix_2_numeric_00087_457,
      near_prefix_2_numeric_00088_457,
      near_prefix_2_numeric_00089_457,
      near_prefix_2_numeric_00090_457,
      near_prefix_2_numeric_00091_457,
      near_prefix_2_numeric_00092_457,
      near_prefix_2_numeric_00093_457,
      near_prefix_2_numeric_00094_457,
      near_prefix_2_numeric_00095_457, trivial⟩

#print axioms near_prefix_2_join_00007_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
