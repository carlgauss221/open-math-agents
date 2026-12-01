import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00560_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 117845041088275939327 222800780807521697791 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00561_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 117845041088275939327 314422407899058274303 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00560_457
#print axioms near_prefix_3_numeric_00561_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
