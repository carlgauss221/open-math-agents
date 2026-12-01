import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1436_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 383634630657928331263, 487300670404803166207]) 166 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1437_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 383634630657928331263, 498650091216252698623]) 159 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1438_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 383634630657928331263, 527497616439822516223]) 159 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1436_327
#print axioms far_prefix_first_numeric_1437_327
#print axioms far_prefix_first_numeric_1438_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
