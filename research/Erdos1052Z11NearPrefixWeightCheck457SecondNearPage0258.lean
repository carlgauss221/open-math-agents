import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01448_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01449_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01450_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 2190080839788595206463 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01451_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01448_457
#print axioms near_prefix_2_numeric_01449_457
#print axioms near_prefix_2_numeric_01450_457
#print axioms near_prefix_2_numeric_01451_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
