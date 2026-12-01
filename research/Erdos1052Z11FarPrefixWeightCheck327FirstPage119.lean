import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_900_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 342821937246779184127]) 55 = true := by
  decide +kernel

theorem far_prefix_first_numeric_901_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 383634630657928331263, 421232720687428272127]) 126 = true := by
  decide +kernel

theorem far_prefix_first_numeric_902_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 383634630657928331263, 487300670404803166207]) 131 = true := by
  decide +kernel

theorem far_prefix_first_numeric_903_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 383634630657928331263, 498650091216252698623]) 124 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_900_327
#print axioms far_prefix_first_numeric_901_327
#print axioms far_prefix_first_numeric_902_327
#print axioms far_prefix_first_numeric_903_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
