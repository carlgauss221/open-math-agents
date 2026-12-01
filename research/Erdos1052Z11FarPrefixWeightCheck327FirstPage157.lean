import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1187_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 342821937246779184127]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1188_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 383634630657928331263]) 98 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1189_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 421232720687428272127]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1190_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 487300670404803166207]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1191_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 498650091216252698623]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1192_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 527497616439822516223]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1193_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 574669824898593973831]) 43 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1194_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 648147725985517666303]) 78 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1187_327
#print axioms far_prefix_first_numeric_1188_327
#print axioms far_prefix_first_numeric_1189_327
#print axioms far_prefix_first_numeric_1190_327
#print axioms far_prefix_first_numeric_1191_327
#print axioms far_prefix_first_numeric_1192_327
#print axioms far_prefix_first_numeric_1193_327
#print axioms far_prefix_first_numeric_1194_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
