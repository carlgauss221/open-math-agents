import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00928_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00929_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00930_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 1994594657339799240703 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00928_457
#print axioms near_prefix_2_numeric_00929_457
#print axioms near_prefix_2_numeric_00930_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
