import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_435_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 648147725985517666303]) 85 = true := by
  decide +kernel

theorem far_prefix_second_numeric_436_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 891203123142730227457
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 891203123142730227457]) 48 = true := by
  decide +kernel

theorem far_prefix_second_numeric_437_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 921302829984080986111
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 921302829984080986111]) 69 = true := by
  decide +kernel

theorem far_prefix_second_numeric_438_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 935394667426513682431
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 935394667426513682431]) 75 = true := by
  decide +kernel

theorem far_prefix_second_numeric_439_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 942757631008264484863
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 942757631008264484863]) 58 = true := by
  decide +kernel

theorem far_prefix_second_numeric_440_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 202913604079687311403, 222800780807521697791]) 77 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_435_327
#print axioms far_prefix_second_numeric_436_327
#print axioms far_prefix_second_numeric_437_327
#print axioms far_prefix_second_numeric_438_327
#print axioms far_prefix_second_numeric_439_327
#print axioms far_prefix_second_numeric_440_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
