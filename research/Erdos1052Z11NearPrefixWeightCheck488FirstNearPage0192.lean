import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00978_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00979_488 : nearPrefixHeadCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00980_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 842465452428012702013 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00981_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00982_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00978_488
#print axioms near_prefix_0_numeric_00979_488
#print axioms near_prefix_0_numeric_00980_488
#print axioms near_prefix_0_numeric_00981_488
#print axioms near_prefix_0_numeric_00982_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
