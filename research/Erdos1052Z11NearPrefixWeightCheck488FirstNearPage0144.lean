import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00697_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00698_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00699_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00700_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 648147725985517666303 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00697_488
#print axioms near_prefix_0_numeric_00698_488
#print axioms near_prefix_0_numeric_00699_488
#print axioms near_prefix_0_numeric_00700_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
