import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00392_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00393_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00394_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00395_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00392_488
#print axioms near_prefix_1_numeric_00393_488
#print axioms near_prefix_1_numeric_00394_488
#print axioms near_prefix_1_numeric_00395_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
