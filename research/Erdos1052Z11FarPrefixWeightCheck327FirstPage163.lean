import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1243_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 383634630657928331263]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1244_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 421232720687428272127]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1245_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 487300670404803166207]) 71 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1243_327
#print axioms far_prefix_first_numeric_1244_327
#print axioms far_prefix_first_numeric_1245_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
