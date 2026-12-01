import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00920_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 2190080839788595206463 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00921_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00922_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 891203123142730227457 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00923_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00920_457
#print axioms near_prefix_2_numeric_00921_457
#print axioms near_prefix_2_numeric_00922_457
#print axioms near_prefix_2_numeric_00923_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
