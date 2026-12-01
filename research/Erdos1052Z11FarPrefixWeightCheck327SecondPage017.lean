import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_071_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 527497616439822516223]) 67 = true := by
  decide +kernel

theorem far_prefix_second_numeric_072_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 81018465710462545231, 574669824898593973831]) 49 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_071_327
#print axioms far_prefix_second_numeric_072_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
