import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_874_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 177917354031751407391]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_875_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 202913604079687311403]) 47 = true := by
  decide +kernel

theorem far_prefix_first_numeric_876_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 222800780807521697791, 314422407899058274303]) 97 = true := by
  decide +kernel

theorem far_prefix_first_numeric_877_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 222800780807521697791, 342821937246779184127]) 88 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_874_327
#print axioms far_prefix_first_numeric_875_327
#print axioms far_prefix_first_numeric_876_327
#print axioms far_prefix_first_numeric_877_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
