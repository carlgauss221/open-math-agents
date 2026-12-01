import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00065_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00066_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00067_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1534538522631621049663 9803234355525965987071 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00065_488
#print axioms near_prefix_0_numeric_00066_488
#print axioms near_prefix_0_numeric_00067_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
