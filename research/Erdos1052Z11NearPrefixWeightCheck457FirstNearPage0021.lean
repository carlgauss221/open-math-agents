import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00094_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00095_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 17383762203182467708417 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00094_457
#print axioms near_prefix_0_numeric_00095_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
