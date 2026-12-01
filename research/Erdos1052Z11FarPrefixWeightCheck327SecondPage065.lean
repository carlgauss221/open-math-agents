import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_441_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 202913604079687311403, 314422407899058274303]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_442_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 202913604079687311403, 342821937246779184127]) 54 = true := by
  decide +kernel

theorem far_prefix_second_numeric_443_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 202913604079687311403, 383634630657928331263]) 102 = true := by
  decide +kernel

theorem far_prefix_second_numeric_444_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 202913604079687311403, 421232720687428272127]) 67 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_441_327
#print axioms far_prefix_second_numeric_442_327
#print axioms far_prefix_second_numeric_443_327
#print axioms far_prefix_second_numeric_444_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
