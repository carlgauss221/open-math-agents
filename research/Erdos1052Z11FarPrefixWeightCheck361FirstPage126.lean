import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_775_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 222800780807521697791]) 77 = true := by
  decide +kernel

theorem far_prefix_first_numeric_776_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 314422407899058274303]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_777_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 342821937246779184127]) 54 = true := by
  decide +kernel

theorem far_prefix_first_numeric_778_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 383634630657928331263]) 102 = true := by
  decide +kernel

theorem far_prefix_first_numeric_779_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 421232720687428272127]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_780_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 487300670404803166207]) 72 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_775_361
#print axioms far_prefix_first_numeric_776_361
#print axioms far_prefix_first_numeric_777_361
#print axioms far_prefix_first_numeric_778_361
#print axioms far_prefix_first_numeric_779_361
#print axioms far_prefix_first_numeric_780_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
