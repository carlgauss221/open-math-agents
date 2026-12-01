import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01169_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 574669824898593973831 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01170_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 574669824898593973831 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01171_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 574669824898593973831 1149339649797187947661 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01172_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 574669824898593973831 1197513616878056488663 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01169_488
#print axioms near_prefix_0_numeric_01170_488
#print axioms near_prefix_0_numeric_01171_488
#print axioms near_prefix_0_numeric_01172_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
