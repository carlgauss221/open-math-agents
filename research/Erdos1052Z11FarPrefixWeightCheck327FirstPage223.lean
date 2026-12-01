import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1629_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 202913604079687311403, 342821937246779184127]) 88 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1630_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 202913604079687311403, 383634630657928331263]) 136 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1631_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 202913604079687311403, 421232720687428272127]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1632_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 202913604079687311403, 487300670404803166207]) 106 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1633_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 202913604079687311403, 498650091216252698623]) 99 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1634_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 202913604079687311403, 527497616439822516223]) 99 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1635_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 117845041088275939327, 202913604079687311403, 574669824898593973831]) 81 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1629_327
#print axioms far_prefix_first_numeric_1630_327
#print axioms far_prefix_first_numeric_1631_327
#print axioms far_prefix_first_numeric_1632_327
#print axioms far_prefix_first_numeric_1633_327
#print axioms far_prefix_first_numeric_1634_327
#print axioms far_prefix_first_numeric_1635_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
