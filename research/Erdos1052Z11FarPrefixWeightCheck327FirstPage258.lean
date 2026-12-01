import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1907_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 202913604079687311403, 383634630657928331263]) 141 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1908_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 202913604079687311403, 421232720687428272127]) 106 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1909_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 202913604079687311403, 487300670404803166207]) 111 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1910_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 202913604079687311403, 498650091216252698623]) 104 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1907_327
#print axioms far_prefix_first_numeric_1908_327
#print axioms far_prefix_first_numeric_1909_327
#print axioms far_prefix_first_numeric_1910_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
