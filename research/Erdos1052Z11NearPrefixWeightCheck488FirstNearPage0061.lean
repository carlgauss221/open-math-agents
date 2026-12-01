import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00308_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00309_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00310_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00311_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00308_488
#print axioms near_prefix_0_numeric_00309_488
#print axioms near_prefix_0_numeric_00310_488
#print axioms near_prefix_0_numeric_00311_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
