import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00417_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00418_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00417_457
#print axioms near_prefix_2_numeric_00418_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
