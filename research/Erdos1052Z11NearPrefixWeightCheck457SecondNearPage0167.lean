import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00999_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01000_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01001_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01002_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 1534538522631621049663 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00999_457
#print axioms near_prefix_2_numeric_01000_457
#print axioms near_prefix_2_numeric_01001_457
#print axioms near_prefix_2_numeric_01002_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
