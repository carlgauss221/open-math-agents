import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00086_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00087_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 935394667426513682431 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00086_488
#print axioms near_prefix_3_numeric_00087_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
