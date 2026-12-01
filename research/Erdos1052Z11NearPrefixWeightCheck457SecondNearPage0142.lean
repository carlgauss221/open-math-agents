import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00895_457 : nearPrefixLateCheck457 false 3 6 43881208024350580539391
      (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791, 383634630657928331263, 648147725985517666303, 1684930904856882839551, 43881208024350580539391]) 243 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00896_457 : nearPrefixLateCheck457 false 3 6 45363262387468670484607
      (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791, 383634630657928331263, 648147725985517666303, 1684930904856882839551, 45363262387468670484607]) 226 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00897_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1729323243444820508671 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00895_457
#print axioms near_prefix_2_numeric_00896_457
#print axioms near_prefix_2_numeric_00897_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
