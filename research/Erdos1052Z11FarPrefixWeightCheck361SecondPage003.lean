import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_039_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 2190080839788595206463
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 2190080839788595206463]) 17 = true := by
  decide +kernel

theorem far_prefix_second_numeric_040_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 2721148123422585257983
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 2721148123422585257983]) 44 = true := by
  decide +kernel

theorem far_prefix_second_numeric_041_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 3011361496229313396223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 3011361496229313396223]) 20 = true := by
  decide +kernel

theorem far_prefix_second_numeric_042_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 4380161736887551497871
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 4380161736887551497871]) 15 = true := by
  decide +kernel

theorem far_prefix_second_numeric_043_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 4633559988187553595391
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 4633559988187553595391]) 31 = true := by
  decide +kernel

theorem far_prefix_second_numeric_044_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 314422407899058274303]) 31 = true := by
  decide +kernel

theorem far_prefix_second_numeric_045_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 342821937246779184127]) 22 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_039_361
#print axioms far_prefix_second_numeric_040_361
#print axioms far_prefix_second_numeric_041_361
#print axioms far_prefix_second_numeric_042_361
#print axioms far_prefix_second_numeric_043_361
#print axioms far_prefix_second_numeric_044_361
#print axioms far_prefix_second_numeric_045_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
