import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00165_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00166_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00167_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00168_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 383634630657928331263 648147725985517666303 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00165_488
#print axioms near_prefix_3_numeric_00166_488
#print axioms near_prefix_3_numeric_00167_488
#print axioms near_prefix_3_numeric_00168_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
