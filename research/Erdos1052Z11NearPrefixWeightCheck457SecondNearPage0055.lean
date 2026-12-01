import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00327_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 264999785091355018394623 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00328_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00329_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00327_457
#print axioms near_prefix_2_numeric_00328_457
#print axioms near_prefix_2_numeric_00329_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
