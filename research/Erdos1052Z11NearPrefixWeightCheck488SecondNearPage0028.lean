import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00138_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 117845041088275939327 9803234355530954362111 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00139_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 117845041088275939327 10884592478940280645777 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00140_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 117845041088275939327 10953302443211727306751 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00141_488 : nearPrefixAtSecondCheck488 57541523968855453 25364273089539473407 117845041088275939327 10970302006087645134847 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00142_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00138_488
#print axioms near_prefix_2_numeric_00139_488
#print axioms near_prefix_2_numeric_00140_488
#print axioms near_prefix_2_numeric_00141_488
#print axioms near_prefix_2_numeric_00142_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
