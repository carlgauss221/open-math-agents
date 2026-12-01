import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2554_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 383634630657928331263]) 138 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2555_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 421232720687428272127]) 103 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2556_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 487300670404803166207]) 108 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2557_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 498650091216252698623]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2558_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 527497616439822516223]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2559_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 574669824898593973831]) 83 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2554_327
#print axioms far_prefix_first_numeric_2555_327
#print axioms far_prefix_first_numeric_2556_327
#print axioms far_prefix_first_numeric_2557_327
#print axioms far_prefix_first_numeric_2558_327
#print axioms far_prefix_first_numeric_2559_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
