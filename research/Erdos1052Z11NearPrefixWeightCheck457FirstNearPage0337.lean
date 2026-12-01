import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_02022_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02023_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02024_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_0_numeric_02025_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 942757631008264484863 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_02022_457
#print axioms near_prefix_0_numeric_02023_457
#print axioms near_prefix_0_numeric_02024_457
#print axioms near_prefix_0_numeric_02025_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
