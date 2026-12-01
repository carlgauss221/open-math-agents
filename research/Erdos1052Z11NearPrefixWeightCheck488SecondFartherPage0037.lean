import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00206_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00207_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00208_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00206_488
#print axioms near_prefix_3_numeric_00207_488
#print axioms near_prefix_3_numeric_00208_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
