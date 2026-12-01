import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00311_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00312_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00313_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00314_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00315_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00311_488
#print axioms near_prefix_1_numeric_00312_488
#print axioms near_prefix_1_numeric_00313_488
#print axioms near_prefix_1_numeric_00314_488
#print axioms near_prefix_1_numeric_00315_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
