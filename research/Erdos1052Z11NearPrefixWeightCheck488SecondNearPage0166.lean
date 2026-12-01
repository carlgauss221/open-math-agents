import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00806_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00807_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00808_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 421232720687428272127 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00806_488
#print axioms near_prefix_2_numeric_00807_488
#print axioms near_prefix_2_numeric_00808_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
