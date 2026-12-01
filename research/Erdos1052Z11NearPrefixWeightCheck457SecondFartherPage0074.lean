import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00431_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00432_457 : nearPrefixAtSecondCheck457 57541523968855453 40509232342592651263 81018465710462545231 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00433_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 177917354031751407391 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00434_457 : nearPrefixAtThirdCheck457 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 202913604079687311403 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00431_457
#print axioms near_prefix_3_numeric_00432_457
#print axioms near_prefix_3_numeric_00433_457
#print axioms near_prefix_3_numeric_00434_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
