import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_526_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 421232720687428272127, 487300670404803166207]) 132 = true := by
  decide +kernel

theorem far_prefix_first_numeric_527_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 421232720687428272127, 498650091216252698623]) 125 = true := by
  decide +kernel

theorem far_prefix_first_numeric_528_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 421232720687428272127, 527497616439822516223]) 125 = true := by
  decide +kernel

theorem far_prefix_first_numeric_529_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 421232720687428272127, 574669824898593973831]) 107 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_526_327
#print axioms far_prefix_first_numeric_527_327
#print axioms far_prefix_first_numeric_528_327
#print axioms far_prefix_first_numeric_529_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
