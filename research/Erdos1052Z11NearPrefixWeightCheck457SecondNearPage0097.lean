import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00514_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00514_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
