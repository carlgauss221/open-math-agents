import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00694_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00695_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00696_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 648147725985517666303 4380161736887551497871 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00694_457
#print axioms near_prefix_0_numeric_00695_457
#print axioms near_prefix_0_numeric_00696_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
