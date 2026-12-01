import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01522_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 421232720687428272127 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01523_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 421232720687428272127 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01524_457 : nearPrefixAtSecondCheck457 57541523968855453 25364273089539473407 421232720687428272127 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01522_457
#print axioms near_prefix_2_numeric_01523_457
#print axioms near_prefix_2_numeric_01524_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
