import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00198_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 117845041088275939327 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00199_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 117845041088275939327 4380161736887551497871 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00198_488
#print axioms near_prefix_0_numeric_00199_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
