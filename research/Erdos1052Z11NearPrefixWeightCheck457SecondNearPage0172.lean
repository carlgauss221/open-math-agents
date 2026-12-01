import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01016_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01017_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01018_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01019_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1534538522631621049663 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01016_457
#print axioms near_prefix_2_numeric_01017_457
#print axioms near_prefix_2_numeric_01018_457
#print axioms near_prefix_2_numeric_01019_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
