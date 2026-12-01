import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00305_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00306_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00307_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 117845041088275939327 4633559988187553595391 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00305_457
#print axioms near_prefix_2_numeric_00306_457
#print axioms near_prefix_2_numeric_00307_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
