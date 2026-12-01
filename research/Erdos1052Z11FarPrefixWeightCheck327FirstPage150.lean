import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1156_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 314422407899058274303]) 64 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1157_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 342821937246779184127]) 55 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1158_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 383634630657928331263]) 103 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1159_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 421232720687428272127]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1160_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 487300670404803166207]) 73 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1156_327
#print axioms far_prefix_first_numeric_1157_327
#print axioms far_prefix_first_numeric_1158_327
#print axioms far_prefix_first_numeric_1159_327
#print axioms far_prefix_first_numeric_1160_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
