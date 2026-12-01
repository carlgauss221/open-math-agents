import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2437_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 222800780807521697791]) 111 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2438_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 314422407899058274303]) 97 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2439_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 342821937246779184127]) 88 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2440_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 383634630657928331263]) 136 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2441_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 421232720687428272127]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2442_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 487300670404803166207]) 106 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2437_327
#print axioms far_prefix_first_numeric_2438_327
#print axioms far_prefix_first_numeric_2439_327
#print axioms far_prefix_first_numeric_2440_327
#print axioms far_prefix_first_numeric_2441_327
#print axioms far_prefix_first_numeric_2442_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
