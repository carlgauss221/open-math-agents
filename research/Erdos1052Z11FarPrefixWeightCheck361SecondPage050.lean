import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_347_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 222800780807521697791]) 38 = true := by
  decide +kernel

theorem far_prefix_second_numeric_348_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 314422407899058274303]) 24 = true := by
  decide +kernel

theorem far_prefix_second_numeric_349_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 342821937246779184127]) 15 = true := by
  decide +kernel

theorem far_prefix_second_numeric_350_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 383634630657928331263]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_351_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 421232720687428272127]) 28 = true := by
  decide +kernel

theorem far_prefix_second_numeric_352_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 487300670404803166207]) 33 = true := by
  decide +kernel

theorem far_prefix_second_numeric_353_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 104485412229994807747, 527497616439822516223]) 26 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_347_361
#print axioms far_prefix_second_numeric_348_361
#print axioms far_prefix_second_numeric_349_361
#print axioms far_prefix_second_numeric_350_361
#print axioms far_prefix_second_numeric_351_361
#print axioms far_prefix_second_numeric_352_361
#print axioms far_prefix_second_numeric_353_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
