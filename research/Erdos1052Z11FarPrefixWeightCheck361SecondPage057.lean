import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_390_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 117845041088275939327
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 104485412229994807747, 117845041088275939327]) 49 = true := by
  decide +kernel

theorem far_prefix_second_numeric_391_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 104485412229994807747, 177917354031751407391]) 15 = true := by
  decide +kernel

theorem far_prefix_second_numeric_392_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 104485412229994807747, 202913604079687311403]) 12 = true := by
  decide +kernel

theorem far_prefix_second_numeric_393_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 104485412229994807747, 222800780807521697791]) 43 = true := by
  decide +kernel

theorem far_prefix_second_numeric_394_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 104485412229994807747, 314422407899058274303]) 29 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_390_361
#print axioms far_prefix_second_numeric_391_361
#print axioms far_prefix_second_numeric_392_361
#print axioms far_prefix_second_numeric_393_361
#print axioms far_prefix_second_numeric_394_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
