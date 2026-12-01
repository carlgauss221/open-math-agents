import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00411_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00412_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00413_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00414_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00411_488
#print axioms near_prefix_0_numeric_00412_488
#print axioms near_prefix_0_numeric_00413_488
#print axioms near_prefix_0_numeric_00414_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
