import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_01003_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 1545350439897193424527 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01004_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 1684930904856882839551 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01005_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_2_numeric_01006_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 648147725985517666303 1994594657339799240703 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_01003_457
#print axioms near_prefix_2_numeric_01004_457
#print axioms near_prefix_2_numeric_01005_457
#print axioms near_prefix_2_numeric_01006_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
