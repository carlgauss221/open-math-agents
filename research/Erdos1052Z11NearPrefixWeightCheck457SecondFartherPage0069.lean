import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00412_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00413_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00414_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00412_457
#print axioms near_prefix_3_numeric_00413_457
#print axioms near_prefix_3_numeric_00414_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
