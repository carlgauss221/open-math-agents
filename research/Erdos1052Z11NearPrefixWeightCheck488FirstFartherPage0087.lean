import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00514_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 111400390403704158943 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00515_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 111400390403704158943 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00516_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 202913604079687311403 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00514_488
#print axioms near_prefix_1_numeric_00515_488
#print axioms near_prefix_1_numeric_00516_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
