import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0012
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0013
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0014
import Erdos1052Z11NearPrefixWeightCheck457SecondNearPage0015

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_join_00006_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523968855453 25364273089539473407 117845041088275939327 1534538522631621049663 = [4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_2_numeric_00073_457,
      near_prefix_2_numeric_00074_457,
      near_prefix_2_numeric_00075_457,
      near_prefix_2_numeric_00076_457,
      near_prefix_2_numeric_00077_457,
      near_prefix_2_numeric_00078_457,
      near_prefix_2_numeric_00079_457,
      near_prefix_2_numeric_00080_457,
      near_prefix_2_numeric_00081_457,
      near_prefix_2_numeric_00082_457,
      near_prefix_2_numeric_00083_457, trivial⟩

#print axioms near_prefix_2_join_00006_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
