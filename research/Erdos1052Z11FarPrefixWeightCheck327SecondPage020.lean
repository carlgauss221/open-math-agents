import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_087_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 2721148123422585257983
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 2721148123422585257983]) 79 = true := by
  decide +kernel

theorem far_prefix_second_numeric_088_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 3011361496229313396223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 3011361496229313396223]) 55 = true := by
  decide +kernel

theorem far_prefix_second_numeric_089_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 177917354031751407391]) 49 = true := by
  decide +kernel

theorem far_prefix_second_numeric_090_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 202913604079687311403]) 46 = true := by
  decide +kernel

theorem far_prefix_second_numeric_091_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 104485412229994807747, 222800780807521697791, 574669824898593973831]) 80 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_087_327
#print axioms far_prefix_second_numeric_088_327
#print axioms far_prefix_second_numeric_089_327
#print axioms far_prefix_second_numeric_090_327
#print axioms far_prefix_second_numeric_091_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
