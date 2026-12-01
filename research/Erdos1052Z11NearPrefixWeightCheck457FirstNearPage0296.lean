import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01790_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01791_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 842465452428012702013 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01790_457
#print axioms near_prefix_0_numeric_01791_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
