import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00134_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 18505519322966204489971 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00135_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 19606468684492554823507 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00136_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1729323243444820508671 27869410607018449829887 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00134_488
#print axioms near_prefix_0_numeric_00135_488
#print axioms near_prefix_0_numeric_00136_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
