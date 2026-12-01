import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00132_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 2721148123422585257983 18505519322966204489971 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00133_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 117845041088275939327 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00134_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 117845041088275939327 4380161736887551497871 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00132_488
#print axioms near_prefix_2_numeric_00133_488
#print axioms near_prefix_2_numeric_00134_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
