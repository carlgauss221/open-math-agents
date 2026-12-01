import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_448_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791]) 40 = true := by
  decide +kernel

theorem far_prefix_first_numeric_449_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 314422407899058274303]) 26 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_448_361
#print axioms far_prefix_first_numeric_449_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
