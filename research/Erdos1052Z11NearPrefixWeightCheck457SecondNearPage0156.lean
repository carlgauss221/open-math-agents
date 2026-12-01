import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00941_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00942_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00943_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 1994594657339799240703 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00941_457
#print axioms near_prefix_2_numeric_00942_457
#print axioms near_prefix_2_numeric_00943_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
