import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_214_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 222800780807521697791, 574669824898593973831]) 117 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_214_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
