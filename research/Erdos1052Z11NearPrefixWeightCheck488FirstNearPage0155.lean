import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00785_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00786_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 4380161736887551497871 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00787_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 648147725985517666303 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00788_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 842465452428012702013 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00789_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00790_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00785_488
#print axioms near_prefix_0_numeric_00786_488
#print axioms near_prefix_0_numeric_00787_488
#print axioms near_prefix_0_numeric_00788_488
#print axioms near_prefix_0_numeric_00789_488
#print axioms near_prefix_0_numeric_00790_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
