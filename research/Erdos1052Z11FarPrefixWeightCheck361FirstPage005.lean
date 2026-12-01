import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_051_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 421232720687428272127]) 35 = true := by
  decide +kernel

theorem far_prefix_first_numeric_052_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 487300670404803166207]) 40 = true := by
  decide +kernel

theorem far_prefix_first_numeric_053_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 498650091216252698623]) 33 = true := by
  decide +kernel

theorem far_prefix_first_numeric_054_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 527497616439822516223]) 33 = true := by
  decide +kernel

theorem far_prefix_first_numeric_055_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 574669824898593973831]) 15 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_051_361
#print axioms far_prefix_first_numeric_052_361
#print axioms far_prefix_first_numeric_053_361
#print axioms far_prefix_first_numeric_054_361
#print axioms far_prefix_first_numeric_055_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
