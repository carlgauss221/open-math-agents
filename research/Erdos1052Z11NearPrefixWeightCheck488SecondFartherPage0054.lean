import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00299_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00300_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00301_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00299_488
#print axioms near_prefix_3_numeric_00300_488
#print axioms near_prefix_3_numeric_00301_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
