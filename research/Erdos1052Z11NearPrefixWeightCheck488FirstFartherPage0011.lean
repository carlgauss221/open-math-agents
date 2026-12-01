import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00066_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 1729323243444820508671 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00067_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 1994594657339799240703 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00068_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00066_488
#print axioms near_prefix_1_numeric_00067_488
#print axioms near_prefix_1_numeric_00068_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
