import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00340_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00341_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00342_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00343_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 8439961874473915773151 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00340_488
#print axioms near_prefix_2_numeric_00341_488
#print axioms near_prefix_2_numeric_00342_488
#print axioms near_prefix_2_numeric_00343_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
