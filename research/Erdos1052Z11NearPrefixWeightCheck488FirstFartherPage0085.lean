import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00505_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00506_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 921302829984080986111 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00507_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 935394667426513682431 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00508_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 111400390403704158943 222800780807521697791 942757631008264484863 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00509_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 111400390403704158943 314422407899058274303 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00505_488
#print axioms near_prefix_1_numeric_00506_488
#print axioms near_prefix_1_numeric_00507_488
#print axioms near_prefix_1_numeric_00508_488
#print axioms near_prefix_1_numeric_00509_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
