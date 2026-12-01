import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00919_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00920_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00921_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 2190080839788595206463 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00922_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00919_488
#print axioms near_prefix_0_numeric_00920_488
#print axioms near_prefix_0_numeric_00921_488
#print axioms near_prefix_0_numeric_00922_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
