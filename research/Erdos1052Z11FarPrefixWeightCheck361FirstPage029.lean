import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_229_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 383634630657928331263]) 99 = true := by
  decide +kernel

theorem far_prefix_first_numeric_230_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 421232720687428272127]) 64 = true := by
  decide +kernel

theorem far_prefix_first_numeric_231_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 487300670404803166207]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_232_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 498650091216252698623]) 62 = true := by
  decide +kernel

theorem far_prefix_first_numeric_233_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 527497616439822516223]) 62 = true := by
  decide +kernel

theorem far_prefix_first_numeric_234_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 222800780807521697791, 574669824898593973831]) 44 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_229_361
#print axioms far_prefix_first_numeric_230_361
#print axioms far_prefix_first_numeric_231_361
#print axioms far_prefix_first_numeric_232_361
#print axioms far_prefix_first_numeric_233_361
#print axioms far_prefix_first_numeric_234_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
