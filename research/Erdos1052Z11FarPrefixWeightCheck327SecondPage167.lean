import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1165_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 342821937246779184127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 342821937246779184127]) 124 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1166_327 :
    farPrefixWeightCheck327 57541523968855453 2 7 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 383634630657928331263, 421232720687428272127]) 195 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1165_327
#print axioms far_prefix_second_numeric_1166_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
