import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00416_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00417_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1371287748987116736511 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00416_488
#print axioms near_prefix_2_numeric_00417_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
