import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1181_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 222800780807521697791, 487300670404803166207]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1182_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 222800780807521697791, 498650091216252698623]) 94 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1183_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 222800780807521697791, 527497616439822516223]) 94 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1184_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 222800780807521697791, 574669824898593973831]) 76 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1185_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 222800780807521697791, 648147725985517666303]) 111 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1186_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 314422407899058274303]) 59 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1181_327
#print axioms far_prefix_first_numeric_1182_327
#print axioms far_prefix_first_numeric_1183_327
#print axioms far_prefix_first_numeric_1184_327
#print axioms far_prefix_first_numeric_1185_327
#print axioms far_prefix_first_numeric_1186_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
