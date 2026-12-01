import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1610_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 222800780807521697791]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1611_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 314422407899058274303]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1612_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 342821937246779184127]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1613_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 383634630657928331263]) 100 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1614_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 421232720687428272127]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1615_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 487300670404803166207]) 70 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1616_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 498650091216252698623]) 63 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1610_327
#print axioms far_prefix_first_numeric_1611_327
#print axioms far_prefix_first_numeric_1612_327
#print axioms far_prefix_first_numeric_1613_327
#print axioms far_prefix_first_numeric_1614_327
#print axioms far_prefix_first_numeric_1615_327
#print axioms far_prefix_first_numeric_1616_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
