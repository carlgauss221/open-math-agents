import Erdos1052Z11NearPrefixWeightTraversal457
import Erdos1052Z11NearPrefixWeightCheck457FirstNearJoin001
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0028
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0030
import Erdos1052Z11NearPrefixWeightCheck457FirstNearPage0031

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearPrefixWeightCheck488 (nearPrefixFirstChoices488 nearPrefixSecondChoices488
  nearPrefixThirdChoices488 nearPrefixFourthChoices488)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_join_00010_457 : nearPrefixAtSecondCheck457 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 = true := by
  unfold nearPrefixAtSecondCheck457
  have hChoices : nearPrefixThirdChoices488 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 = [4380161736887551497871, 4633559988187553595391, 6586324892829310687651, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751, 13479447061990845223993, 17383762203182467708417, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887, 30168330516741023596543] := by decide +kernel
  rw [hChoices]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  exact ⟨near_prefix_0_numeric_00118_457,
      near_prefix_0_join_00009_457,
      near_prefix_0_numeric_00133_457,
      near_prefix_0_numeric_00134_457,
      near_prefix_0_numeric_00135_457,
      near_prefix_0_numeric_00136_457,
      near_prefix_0_numeric_00137_457,
      near_prefix_0_numeric_00138_457,
      near_prefix_0_numeric_00139_457,
      near_prefix_0_numeric_00140_457,
      near_prefix_0_numeric_00141_457,
      near_prefix_0_numeric_00142_457,
      near_prefix_0_numeric_00143_457, trivial⟩

#print axioms near_prefix_0_join_00010_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
