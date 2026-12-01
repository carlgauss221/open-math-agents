import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00651_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00652_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00653_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00654_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 1371287748987116736511 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00651_488
#print axioms near_prefix_2_numeric_00652_488
#print axioms near_prefix_2_numeric_00653_488
#print axioms near_prefix_2_numeric_00654_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
