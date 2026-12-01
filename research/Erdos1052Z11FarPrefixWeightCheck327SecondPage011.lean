import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_048_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 1360574061077725959937
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1360574061077725959937]) 105 = true := by
  decide +kernel

theorem far_prefix_second_numeric_049_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 1371287748987116736511
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1371287748987116736511]) 116 = true := by
  decide +kernel

theorem far_prefix_second_numeric_050_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 1534538522631621049663
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1534538522631621049663]) 110 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_048_327
#print axioms far_prefix_second_numeric_049_327
#print axioms far_prefix_second_numeric_050_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
