import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00351_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00352_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00353_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 4380161736887551497871 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00351_488
#print axioms near_prefix_2_numeric_00352_488
#print axioms near_prefix_2_numeric_00353_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
