import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00985_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00986_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1545350439897193424527 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00987_457 : nearPrefixHeadCheck457 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1684930904856882839551 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00985_457
#print axioms near_prefix_2_numeric_00986_457
#print axioms near_prefix_2_numeric_00987_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
