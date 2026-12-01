import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_767_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 222800780807521697791]) 75 = true := by
  decide +kernel

theorem far_prefix_second_numeric_768_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 314422407899058274303]) 61 = true := by
  decide +kernel

theorem far_prefix_second_numeric_769_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 342821937246779184127]) 52 = true := by
  decide +kernel

theorem far_prefix_second_numeric_770_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 383634630657928331263]) 100 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_767_327
#print axioms far_prefix_second_numeric_768_327
#print axioms far_prefix_second_numeric_769_327
#print axioms far_prefix_second_numeric_770_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
