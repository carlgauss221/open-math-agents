import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00780_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00781_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 1545350439897193424527 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00782_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00783_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 383634630657928331263 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00784_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00785_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00780_488
#print axioms near_prefix_2_numeric_00781_488
#print axioms near_prefix_2_numeric_00782_488
#print axioms near_prefix_2_numeric_00783_488
#print axioms near_prefix_2_numeric_00784_488
#print axioms near_prefix_2_numeric_00785_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
