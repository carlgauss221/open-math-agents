import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00382_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00383_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00384_488 : nearPrefixAtFirstCheck488 57541523968855453 40509232342592651263 527497616439822516223 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00382_488
#print axioms near_prefix_3_numeric_00383_488
#print axioms near_prefix_3_numeric_00384_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
