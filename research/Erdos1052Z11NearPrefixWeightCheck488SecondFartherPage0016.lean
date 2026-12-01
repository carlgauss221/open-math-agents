import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00084_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 70243201813508792023 104485412229994807747 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00085_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 891203123142730227457 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00084_488
#print axioms near_prefix_3_numeric_00085_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
