import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00647_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00648_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00649_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00647_457
#print axioms near_prefix_0_numeric_00648_457
#print axioms near_prefix_0_numeric_00649_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
