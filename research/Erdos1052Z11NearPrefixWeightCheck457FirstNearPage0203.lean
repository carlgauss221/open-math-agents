import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01310_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01311_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01312_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 1197513616878056488663 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01310_457
#print axioms near_prefix_0_numeric_01311_457
#print axioms near_prefix_0_numeric_01312_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
