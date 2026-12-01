import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00098_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 842465452428012702013 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00099_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00100_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00101_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 62331255119565671263 942757631008264484863 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00098_488
#print axioms near_prefix_1_numeric_00099_488
#print axioms near_prefix_1_numeric_00100_488
#print axioms near_prefix_1_numeric_00101_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
