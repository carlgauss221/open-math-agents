import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01003_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 2190080839788595206463 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01004_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01005_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 498650091216252698623 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01006_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 527497616439822516223 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01003_488
#print axioms near_prefix_0_numeric_01004_488
#print axioms near_prefix_0_numeric_01005_488
#print axioms near_prefix_0_numeric_01006_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
