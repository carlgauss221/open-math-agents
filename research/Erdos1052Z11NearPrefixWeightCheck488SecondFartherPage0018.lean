import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00088_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00089_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1197513616878056488663 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00090_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00091_488 : nearPrefixAtThirdCheck488 57541523968855453 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00088_488
#print axioms near_prefix_3_numeric_00089_488
#print axioms near_prefix_3_numeric_00090_488
#print axioms near_prefix_3_numeric_00091_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
