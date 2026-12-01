import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00655_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00656_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 314422407899058274303 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00657_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00655_488
#print axioms near_prefix_2_numeric_00656_488
#print axioms near_prefix_2_numeric_00657_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
