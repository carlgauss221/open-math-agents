import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00680_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00681_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00682_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00683_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1534538522631621049663 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00680_457
#print axioms near_prefix_0_numeric_00681_457
#print axioms near_prefix_0_numeric_00682_457
#print axioms near_prefix_0_numeric_00683_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
