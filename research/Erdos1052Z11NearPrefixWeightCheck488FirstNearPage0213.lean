import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01079_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01080_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01081_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01079_488
#print axioms near_prefix_0_numeric_01080_488
#print axioms near_prefix_0_numeric_01081_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
