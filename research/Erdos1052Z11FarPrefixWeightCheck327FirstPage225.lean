import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1637_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 314422407899058274303]) 95 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1638_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 342821937246779184127]) 86 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1639_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 383634630657928331263]) 134 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1640_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 421232720687428272127]) 99 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1641_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 487300670404803166207]) 104 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1642_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 498650091216252698623]) 97 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1637_327
#print axioms far_prefix_first_numeric_1638_327
#print axioms far_prefix_first_numeric_1639_327
#print axioms far_prefix_first_numeric_1640_327
#print axioms far_prefix_first_numeric_1641_327
#print axioms far_prefix_first_numeric_1642_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
