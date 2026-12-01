import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01475_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01476_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 921302829984080986111 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01475_457
#print axioms near_prefix_2_numeric_01476_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
