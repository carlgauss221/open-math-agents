import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01354_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01355_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01356_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01357_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1545350439897193424527 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01354_457
#print axioms near_prefix_0_numeric_01355_457
#print axioms near_prefix_0_numeric_01356_457
#print axioms near_prefix_0_numeric_01357_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
