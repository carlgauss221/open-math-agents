import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_033_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 1371287748987116736511
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1371287748987116736511]) 57 = true := by
  decide +kernel

theorem far_prefix_second_numeric_034_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 1534538522631621049663
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1534538522631621049663]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_035_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 1545350439897193424527
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1545350439897193424527]) 49 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_033_327
#print axioms far_prefix_second_numeric_034_327
#print axioms far_prefix_second_numeric_035_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
