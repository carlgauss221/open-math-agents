import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_113_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 342821937246779184127]) 54 = true := by
  decide +kernel

theorem far_prefix_second_numeric_114_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 383634630657928331263, 421232720687428272127]) 125 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_113_327
#print axioms far_prefix_second_numeric_114_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
