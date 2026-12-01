import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_036_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 1684930904856882839551
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1684930904856882839551]) 74 = true := by
  decide +kernel

theorem far_prefix_second_numeric_037_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 1729323243444820508671
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1729323243444820508671]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_038_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 1994594657339799240703
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1994594657339799240703]) 64 = true := by
  decide +kernel

theorem far_prefix_second_numeric_039_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 2190080839788595206463
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 2190080839788595206463]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_040_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 2721148123422585257983
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 2721148123422585257983]) 78 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_036_327
#print axioms far_prefix_second_numeric_037_327
#print axioms far_prefix_second_numeric_038_327
#print axioms far_prefix_second_numeric_039_327
#print axioms far_prefix_second_numeric_040_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
