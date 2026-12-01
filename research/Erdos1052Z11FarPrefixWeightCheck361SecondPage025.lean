import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_181_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 222800780807521697791]) 43 = true := by
  decide +kernel

theorem far_prefix_second_numeric_182_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 314422407899058274303]) 29 = true := by
  decide +kernel

theorem far_prefix_second_numeric_183_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 342821937246779184127]) 20 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_181_361
#print axioms far_prefix_second_numeric_182_361
#print axioms far_prefix_second_numeric_183_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
