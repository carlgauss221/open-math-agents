import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01029_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01030_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01031_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 1371287748987116736511 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01029_457
#print axioms near_prefix_2_numeric_01030_457
#print axioms near_prefix_2_numeric_01031_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
