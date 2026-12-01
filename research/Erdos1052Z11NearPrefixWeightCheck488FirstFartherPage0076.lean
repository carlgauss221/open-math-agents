import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00454_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 177917354031751407391 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00455_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 202913604079687311403 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00454_488
#print axioms near_prefix_1_numeric_00455_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
