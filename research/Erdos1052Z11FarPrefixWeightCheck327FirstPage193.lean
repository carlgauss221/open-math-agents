import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1470_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791, 383634630657928331263]) 132 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1471_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791, 421232720687428272127]) 97 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1472_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791, 487300670404803166207]) 102 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1473_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791, 498650091216252698623]) 95 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1474_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791, 527497616439822516223]) 95 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1475_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791, 574669824898593973831]) 77 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1476_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 222800780807521697791, 648147725985517666303]) 112 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1477_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 314422407899058274303]) 60 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1470_327
#print axioms far_prefix_first_numeric_1471_327
#print axioms far_prefix_first_numeric_1472_327
#print axioms far_prefix_first_numeric_1473_327
#print axioms far_prefix_first_numeric_1474_327
#print axioms far_prefix_first_numeric_1475_327
#print axioms far_prefix_first_numeric_1476_327
#print axioms far_prefix_first_numeric_1477_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
