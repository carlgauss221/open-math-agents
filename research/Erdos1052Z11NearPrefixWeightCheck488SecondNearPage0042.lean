import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00231_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00232_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00233_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00234_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00231_488
#print axioms near_prefix_2_numeric_00232_488
#print axioms near_prefix_2_numeric_00233_488
#print axioms near_prefix_2_numeric_00234_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
