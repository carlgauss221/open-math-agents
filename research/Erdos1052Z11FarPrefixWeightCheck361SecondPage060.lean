import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_409_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 314422407899058274303
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 314422407899058274303]) 99 = true := by
  decide +kernel

theorem far_prefix_second_numeric_410_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 342821937246779184127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 342821937246779184127]) 90 = true := by
  decide +kernel

theorem far_prefix_second_numeric_411_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 383634630657928331263
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 383634630657928331263]) 138 = true := by
  decide +kernel

theorem far_prefix_second_numeric_412_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 421232720687428272127]) 103 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_409_361
#print axioms far_prefix_second_numeric_410_361
#print axioms far_prefix_second_numeric_411_361
#print axioms far_prefix_second_numeric_412_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
