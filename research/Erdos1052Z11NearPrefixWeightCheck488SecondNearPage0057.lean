import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00291_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 177917354031751407391 2190080839788595206463 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00292_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 177917354031751407391 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00293_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 177917354031751407391 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00294_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00291_488
#print axioms near_prefix_2_numeric_00292_488
#print axioms near_prefix_2_numeric_00293_488
#print axioms near_prefix_2_numeric_00294_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
