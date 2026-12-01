import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00622_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00623_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00622_488
#print axioms near_prefix_0_numeric_00623_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
