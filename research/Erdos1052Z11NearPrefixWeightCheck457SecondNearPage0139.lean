import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00871_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1545350439897193424527 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00872_457 : nearPrefixLateCheck457 false 3 6 5185181805469602894847
      (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791, 383634630657928331263, 648147725985517666303, 1684930904856882839551, 5185181805469602894847]) 229 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00871_457
#print axioms near_prefix_2_numeric_00872_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
