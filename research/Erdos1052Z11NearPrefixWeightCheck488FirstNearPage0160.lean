import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00817_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00818_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00819_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00817_488
#print axioms near_prefix_0_numeric_00818_488
#print axioms near_prefix_0_numeric_00819_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
