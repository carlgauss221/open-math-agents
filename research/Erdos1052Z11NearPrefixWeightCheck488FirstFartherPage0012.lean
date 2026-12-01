import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00069_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00070_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 527497616439822516223 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00069_488
#print axioms near_prefix_1_numeric_00070_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
