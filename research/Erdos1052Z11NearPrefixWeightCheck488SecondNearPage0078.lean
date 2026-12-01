import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00389_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00390_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00391_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00392_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 1534538522631621049663 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00389_488
#print axioms near_prefix_2_numeric_00390_488
#print axioms near_prefix_2_numeric_00391_488
#print axioms near_prefix_2_numeric_00392_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
