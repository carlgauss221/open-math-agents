import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2261_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 383634630657928331263, 421232720687428272127]) 163 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2262_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 383634630657928331263, 487300670404803166207]) 168 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2263_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 383634630657928331263, 498650091216252698623]) 161 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2261_327
#print axioms far_prefix_first_numeric_2262_327
#print axioms far_prefix_first_numeric_2263_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
