import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_487_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 314422407899058274303]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_488_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 342821937246779184127]) 54 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_487_327
#print axioms far_prefix_second_numeric_488_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
