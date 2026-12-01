import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00471_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00472_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00473_457 : nearPrefixAtThirdCheck457 57541523968855453 25364273089539473407 177917354031751407391 527497616439822516223 1197513616878056488663 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00471_457
#print axioms near_prefix_2_numeric_00472_457
#print axioms near_prefix_2_numeric_00473_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
