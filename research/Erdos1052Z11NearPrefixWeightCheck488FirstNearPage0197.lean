import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01008_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01009_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 487300670404803166207 842465452428012702013 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01008_488
#print axioms near_prefix_0_numeric_01009_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
