import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01012_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01013_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01014_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01015_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01012_457
#print axioms near_prefix_0_numeric_01013_457
#print axioms near_prefix_0_numeric_01014_457
#print axioms near_prefix_0_numeric_01015_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
