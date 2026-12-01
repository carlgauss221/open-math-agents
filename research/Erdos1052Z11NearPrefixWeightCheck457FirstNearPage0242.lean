import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01497_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01498_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01499_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01497_457
#print axioms near_prefix_0_numeric_01498_457
#print axioms near_prefix_0_numeric_01499_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
