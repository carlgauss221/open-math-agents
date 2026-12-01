import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_407_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 202913604079687311403]) 49 = true := by
  decide +kernel

theorem far_prefix_second_numeric_408_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 222800780807521697791, 314422407899058274303]) 99 = true := by
  decide +kernel

theorem far_prefix_second_numeric_409_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 222800780807521697791, 342821937246779184127]) 90 = true := by
  decide +kernel

theorem far_prefix_second_numeric_410_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 222800780807521697791, 383634630657928331263]) 138 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_407_327
#print axioms far_prefix_second_numeric_408_327
#print axioms far_prefix_second_numeric_409_327
#print axioms far_prefix_second_numeric_410_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
