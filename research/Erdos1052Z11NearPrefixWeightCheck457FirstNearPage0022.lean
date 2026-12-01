import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00096_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00097_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 19606468684492554823507 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00098_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 30168330516741023596543 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00096_457
#print axioms near_prefix_0_numeric_00097_457
#print axioms near_prefix_0_numeric_00098_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
