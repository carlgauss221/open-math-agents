import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00241_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00242_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00241_488
#print axioms near_prefix_3_numeric_00242_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
