import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00168_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00169_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00170_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00171_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 70243201813508792023 202913604079687311403 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00168_457
#print axioms near_prefix_3_numeric_00169_457
#print axioms near_prefix_3_numeric_00170_457
#print axioms near_prefix_3_numeric_00171_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
