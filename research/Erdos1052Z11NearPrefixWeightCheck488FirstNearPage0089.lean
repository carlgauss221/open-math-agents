import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00454_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00455_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00456_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00457_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00458_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00459_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4633559988187553595391 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00454_488
#print axioms near_prefix_0_numeric_00455_488
#print axioms near_prefix_0_numeric_00456_488
#print axioms near_prefix_0_numeric_00457_488
#print axioms near_prefix_0_numeric_00458_488
#print axioms near_prefix_0_numeric_00459_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
