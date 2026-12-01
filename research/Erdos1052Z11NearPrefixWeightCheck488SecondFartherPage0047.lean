import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00265_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 81018465710462545231 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00266_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 81018465710462545231 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00267_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 81018465710462545231 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00265_488
#print axioms near_prefix_3_numeric_00266_488
#print axioms near_prefix_3_numeric_00267_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
