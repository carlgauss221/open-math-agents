import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1460_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 177917354031751407391, 383634630657928331263]) 104 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1461_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 177917354031751407391, 421232720687428272127]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1462_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 177917354031751407391, 487300670404803166207]) 74 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1463_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 177917354031751407391, 498650091216252698623]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1464_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 177917354031751407391, 527497616439822516223]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1465_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 177917354031751407391, 574669824898593973831]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1466_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 177917354031751407391, 648147725985517666303]) 84 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1460_327
#print axioms far_prefix_first_numeric_1461_327
#print axioms far_prefix_first_numeric_1462_327
#print axioms far_prefix_first_numeric_1463_327
#print axioms far_prefix_first_numeric_1464_327
#print axioms far_prefix_first_numeric_1465_327
#print axioms far_prefix_first_numeric_1466_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
