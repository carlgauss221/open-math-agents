import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2248_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 314422407899058274303, 342821937246779184127]) 111 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2249_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 314422407899058274303, 383634630657928331263]) 159 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2250_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 314422407899058274303, 421232720687428272127]) 124 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2251_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 314422407899058274303, 487300670404803166207]) 129 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2248_327
#print axioms far_prefix_first_numeric_2249_327
#print axioms far_prefix_first_numeric_2250_327
#print axioms far_prefix_first_numeric_2251_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
