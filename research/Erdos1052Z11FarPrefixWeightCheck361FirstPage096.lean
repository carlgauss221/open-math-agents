import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_611_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 342821937246779184127]) 57 = true := by
  decide +kernel

theorem far_prefix_first_numeric_612_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 383634630657928331263, 421232720687428272127]) 128 = true := by
  decide +kernel

theorem far_prefix_first_numeric_613_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 383634630657928331263, 487300670404803166207]) 133 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_611_361
#print axioms far_prefix_first_numeric_612_361
#print axioms far_prefix_first_numeric_613_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
