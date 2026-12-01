import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00519_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00520_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00521_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 1545350439897193424527 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00519_488
#print axioms near_prefix_2_numeric_00520_488
#print axioms near_prefix_2_numeric_00521_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
