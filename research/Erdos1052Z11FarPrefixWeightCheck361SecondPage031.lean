import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_221_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 222800780807521697791, 314422407899058274303]) 97 = true := by
  decide +kernel

theorem far_prefix_second_numeric_222_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 222800780807521697791, 342821937246779184127]) 88 = true := by
  decide +kernel

theorem far_prefix_second_numeric_223_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 222800780807521697791, 383634630657928331263]) 136 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_221_361
#print axioms far_prefix_second_numeric_222_361
#print axioms far_prefix_second_numeric_223_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
