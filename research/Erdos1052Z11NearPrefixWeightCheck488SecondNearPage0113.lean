import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00554_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00555_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00556_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00557_488 : nearPrefixHeadCheck488 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 487300670404803166207 891203123142730227457 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00554_488
#print axioms near_prefix_2_numeric_00555_488
#print axioms near_prefix_2_numeric_00556_488
#print axioms near_prefix_2_numeric_00557_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
