import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_527_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 177917354031751407391]) 47 = true := by
  decide +kernel

theorem far_prefix_second_numeric_528_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 202913604079687311403]) 44 = true := by
  decide +kernel

theorem far_prefix_second_numeric_529_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 222800780807521697791, 314422407899058274303]) 94 = true := by
  decide +kernel

theorem far_prefix_second_numeric_530_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 222800780807521697791, 342821937246779184127]) 85 = true := by
  decide +kernel

theorem far_prefix_second_numeric_531_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 222800780807521697791, 383634630657928331263]) 133 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_527_327
#print axioms far_prefix_second_numeric_528_327
#print axioms far_prefix_second_numeric_529_327
#print axioms far_prefix_second_numeric_530_327
#print axioms far_prefix_second_numeric_531_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
