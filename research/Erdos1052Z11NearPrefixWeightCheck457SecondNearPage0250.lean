import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01402_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01403_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01404_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01405_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 942757631008264484863 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01402_457
#print axioms near_prefix_2_numeric_01403_457
#print axioms near_prefix_2_numeric_01404_457
#print axioms near_prefix_2_numeric_01405_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
