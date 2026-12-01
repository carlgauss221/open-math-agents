import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_243_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 421232720687428272127]) 31 = true := by
  decide +kernel

theorem far_prefix_first_numeric_244_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 487300670404803166207]) 36 = true := by
  decide +kernel

theorem far_prefix_first_numeric_245_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 498650091216252698623]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_246_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 527497616439822516223]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_247_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 574669824898593973831]) 11 = true := by
  decide +kernel

theorem far_prefix_first_numeric_248_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 648147725985517666303]) 46 = true := by
  decide +kernel

theorem far_prefix_first_numeric_249_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 81018465710462545231, 202913604079687311403]) 12 = true := by
  decide +kernel

theorem far_prefix_first_numeric_250_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 81018465710462545231, 222800780807521697791]) 43 = true := by
  decide +kernel

theorem far_prefix_first_numeric_251_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 81018465710462545231, 314422407899058274303]) 29 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_243_361
#print axioms far_prefix_first_numeric_244_361
#print axioms far_prefix_first_numeric_245_361
#print axioms far_prefix_first_numeric_246_361
#print axioms far_prefix_first_numeric_247_361
#print axioms far_prefix_first_numeric_248_361
#print axioms far_prefix_first_numeric_249_361
#print axioms far_prefix_first_numeric_250_361
#print axioms far_prefix_first_numeric_251_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
