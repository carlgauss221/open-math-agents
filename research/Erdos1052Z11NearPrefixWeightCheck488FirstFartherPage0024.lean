import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00127_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1360574061077725959937 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00128_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1371287748987116736511 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00129_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1534538522631621049663 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00130_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 117845041088275939327 1684930904856882839551 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00127_488
#print axioms near_prefix_1_numeric_00128_488
#print axioms near_prefix_1_numeric_00129_488
#print axioms near_prefix_1_numeric_00130_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
