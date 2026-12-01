import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_150_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 177917354031751407391, 648147725985517666303]) 124 = true := by
  decide +kernel

theorem far_prefix_second_numeric_151_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 891203123142730227457
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 177917354031751407391, 891203123142730227457]) 87 = true := by
  decide +kernel

theorem far_prefix_second_numeric_152_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 921302829984080986111
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 177917354031751407391, 921302829984080986111]) 108 = true := by
  decide +kernel

theorem far_prefix_second_numeric_153_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 935394667426513682431
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 177917354031751407391, 935394667426513682431]) 114 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_150_327
#print axioms far_prefix_second_numeric_151_327
#print axioms far_prefix_second_numeric_152_327
#print axioms far_prefix_second_numeric_153_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
