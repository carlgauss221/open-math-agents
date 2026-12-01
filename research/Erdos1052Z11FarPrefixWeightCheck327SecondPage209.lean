import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1424_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 222800780807521697791]) 74 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1425_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 314422407899058274303]) 60 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1426_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 342821937246779184127]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1427_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 383634630657928331263]) 99 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1428_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 421232720687428272127]) 64 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1429_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 104485412229994807747, 487300670404803166207]) 69 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1430_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 117845041088275939327, 177917354031751407391, 202913604079687311403]) 85 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1424_327
#print axioms far_prefix_second_numeric_1425_327
#print axioms far_prefix_second_numeric_1426_327
#print axioms far_prefix_second_numeric_1427_327
#print axioms far_prefix_second_numeric_1428_327
#print axioms far_prefix_second_numeric_1429_327
#print axioms far_prefix_second_numeric_1430_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
