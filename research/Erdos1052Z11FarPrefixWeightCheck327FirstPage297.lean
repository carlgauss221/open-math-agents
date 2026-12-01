import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2181_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 177917354031751407391, 383634630657928331263]) 145 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2182_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 177917354031751407391, 421232720687428272127]) 110 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2183_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 177917354031751407391, 487300670404803166207]) 115 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2184_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 177917354031751407391, 498650091216252698623]) 108 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2181_327
#print axioms far_prefix_first_numeric_2182_327
#print axioms far_prefix_first_numeric_2183_327
#print axioms far_prefix_first_numeric_2184_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
