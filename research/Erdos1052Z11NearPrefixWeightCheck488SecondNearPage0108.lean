import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00522_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00523_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00524_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00525_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 222800780807521697791 2190080839788595206463 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00522_488
#print axioms near_prefix_2_numeric_00523_488
#print axioms near_prefix_2_numeric_00524_488
#print axioms near_prefix_2_numeric_00525_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
