import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01775_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01776_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01777_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01778_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 1371287748987116736511 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01775_457
#print axioms near_prefix_0_numeric_01776_457
#print axioms near_prefix_0_numeric_01777_457
#print axioms near_prefix_0_numeric_01778_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
