import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00036_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00037_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00038_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 62331255119565671263 314422407899058274303 527497616439822516223 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00036_488
#print axioms near_prefix_3_numeric_00037_488
#print axioms near_prefix_3_numeric_00038_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
