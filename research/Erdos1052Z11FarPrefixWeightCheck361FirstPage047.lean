import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_348_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 421232720687428272127]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_349_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 487300670404803166207]) 73 = true := by
  decide +kernel

theorem far_prefix_first_numeric_350_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 498650091216252698623]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_351_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 527497616439822516223]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_352_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 574669824898593973831]) 48 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_348_361
#print axioms far_prefix_first_numeric_349_361
#print axioms far_prefix_first_numeric_350_361
#print axioms far_prefix_first_numeric_351_361
#print axioms far_prefix_first_numeric_352_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
