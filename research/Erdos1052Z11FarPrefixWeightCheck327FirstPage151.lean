import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1161_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 498650091216252698623]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1162_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 527497616439822516223]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1163_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 574669824898593973831]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1164_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 648147725985517666303]) 83 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1165_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 177917354031751407391, 842465452428012702013]) 46 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1166_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 202913604079687311403, 222800780807521697791]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1167_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 202913604079687311403, 314422407899058274303]) 61 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1161_327
#print axioms far_prefix_first_numeric_1162_327
#print axioms far_prefix_first_numeric_1163_327
#print axioms far_prefix_first_numeric_1164_327
#print axioms far_prefix_first_numeric_1165_327
#print axioms far_prefix_first_numeric_1166_327
#print axioms far_prefix_first_numeric_1167_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
