import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00034_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 18505519322966204489971 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00035_488 : nearPrefixAtSecondCheck488 57541523965341613 25364273089539473407 111400390403704158943 19606468684492554823507 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00036_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355525965987071 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00034_488
#print axioms near_prefix_0_numeric_00035_488
#print axioms near_prefix_0_numeric_00036_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
