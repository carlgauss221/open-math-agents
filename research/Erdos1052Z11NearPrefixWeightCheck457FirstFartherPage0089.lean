import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00492_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00493_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00494_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 498650091216252698623 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00492_457
#print axioms near_prefix_1_numeric_00493_457
#print axioms near_prefix_1_numeric_00494_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
