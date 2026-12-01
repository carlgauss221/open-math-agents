import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_494_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 117845041088275939327, 222800780807521697791]) 80 = true := by
  decide +kernel

theorem far_prefix_first_numeric_495_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 117845041088275939327, 314422407899058274303]) 66 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_494_361
#print axioms far_prefix_first_numeric_495_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
