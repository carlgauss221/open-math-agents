import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00597_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00598_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00599_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 891203123142730227457 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00600_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00601_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00597_488
#print axioms near_prefix_2_numeric_00598_488
#print axioms near_prefix_2_numeric_00599_488
#print axioms near_prefix_2_numeric_00600_488
#print axioms near_prefix_2_numeric_00601_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
