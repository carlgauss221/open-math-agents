import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00003_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 10970302006087645134847 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00004_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 117845041088275939327 1197513616878056488663 17383762203182467708417 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00003_488
#print axioms near_prefix_2_numeric_00004_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
