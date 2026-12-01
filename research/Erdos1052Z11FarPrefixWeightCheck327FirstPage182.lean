import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1421_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 314422407899058274303, 383634630657928331263]) 157 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1422_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 314422407899058274303, 421232720687428272127]) 122 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1421_327
#print axioms far_prefix_first_numeric_1422_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
