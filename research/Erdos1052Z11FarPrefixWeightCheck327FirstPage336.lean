import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2431_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 177917354031751407391, 421232720687428272127]) 106 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2432_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 177917354031751407391, 487300670404803166207]) 111 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2433_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 177917354031751407391, 498650091216252698623]) 104 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2434_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 177917354031751407391, 527497616439822516223]) 104 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2435_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 177917354031751407391, 574669824898593973831]) 86 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2436_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 202913604079687311403]) 80 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2431_327
#print axioms far_prefix_first_numeric_2432_327
#print axioms far_prefix_first_numeric_2433_327
#print axioms far_prefix_first_numeric_2434_327
#print axioms far_prefix_first_numeric_2435_327
#print axioms far_prefix_first_numeric_2436_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
