import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_02267_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02268_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02269_457 : nearPrefixAtFirstCheck457 57541523965341613 25364273089539473407 1371287748987116736511 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_02267_457
#print axioms near_prefix_0_numeric_02268_457
#print axioms near_prefix_0_numeric_02269_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
