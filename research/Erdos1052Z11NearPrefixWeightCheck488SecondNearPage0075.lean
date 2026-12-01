import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00377_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2190080839788595206463 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00378_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00379_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00380_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 4380161736887551497871 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00377_488
#print axioms near_prefix_2_numeric_00378_488
#print axioms near_prefix_2_numeric_00379_488
#print axioms near_prefix_2_numeric_00380_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
