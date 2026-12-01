import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_961_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 921302829984080986111
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 222800780807521697791, 921302829984080986111]) 133 = true := by
  decide +kernel

theorem far_prefix_second_numeric_962_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 935394667426513682431
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 222800780807521697791, 935394667426513682431]) 139 = true := by
  decide +kernel

theorem far_prefix_second_numeric_963_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 942757631008264484863
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 222800780807521697791, 942757631008264484863]) 122 = true := by
  decide +kernel

theorem far_prefix_second_numeric_964_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 314422407899058274303]) 97 = true := by
  decide +kernel

theorem far_prefix_second_numeric_965_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 117845041088275939327, 342821937246779184127]) 88 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_961_327
#print axioms far_prefix_second_numeric_962_327
#print axioms far_prefix_second_numeric_963_327
#print axioms far_prefix_second_numeric_964_327
#print axioms far_prefix_second_numeric_965_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
