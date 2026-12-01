import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00001_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00002_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00001_488
#print axioms near_prefix_2_numeric_00002_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
