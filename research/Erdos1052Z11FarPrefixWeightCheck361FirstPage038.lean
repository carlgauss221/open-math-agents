import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_293_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 222800780807521697791]) 44 = true := by
  decide +kernel

theorem far_prefix_first_numeric_294_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 314422407899058274303]) 30 = true := by
  decide +kernel

theorem far_prefix_first_numeric_295_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 111400390403704158943, 342821937246779184127]) 21 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_293_361
#print axioms far_prefix_first_numeric_294_361
#print axioms far_prefix_first_numeric_295_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
