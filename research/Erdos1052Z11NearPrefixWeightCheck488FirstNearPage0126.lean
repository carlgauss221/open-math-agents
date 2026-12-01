import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00625_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00626_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00627_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00628_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 1197513616878056488663 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00625_488
#print axioms near_prefix_0_numeric_00626_488
#print axioms near_prefix_0_numeric_00627_488
#print axioms near_prefix_0_numeric_00628_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
