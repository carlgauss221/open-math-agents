import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00544_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00545_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00546_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 117845041088275939327 222800780807521697791 498650091216252698623 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00544_488
#print axioms near_prefix_1_numeric_00545_488
#print axioms near_prefix_1_numeric_00546_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
