import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_046_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 1149339649797187947661
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1149339649797187947661]) 105 = true := by
  decide +kernel

theorem far_prefix_second_numeric_047_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 1197513616878056488663
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1197513616878056488663]) 107 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_046_327
#print axioms far_prefix_second_numeric_047_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
