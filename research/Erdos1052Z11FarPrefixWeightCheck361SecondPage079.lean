import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_516_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 177917354031751407391
    (prefixProducts 57541523968855453 [62331255119565671263, 177917354031751407391]) 10 = true := by
  decide +kernel

theorem far_prefix_second_numeric_517_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 202913604079687311403]) 7 = true := by
  decide +kernel

theorem far_prefix_second_numeric_518_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 222800780807521697791
    (prefixProducts 57541523968855453 [62331255119565671263, 222800780807521697791]) 38 = true := by
  decide +kernel

theorem far_prefix_second_numeric_519_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 314422407899058274303
    (prefixProducts 57541523968855453 [62331255119565671263, 314422407899058274303]) 24 = true := by
  decide +kernel

theorem far_prefix_second_numeric_520_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 342821937246779184127
    (prefixProducts 57541523968855453 [62331255119565671263, 342821937246779184127]) 15 = true := by
  decide +kernel

theorem far_prefix_second_numeric_521_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 383634630657928331263
    (prefixProducts 57541523968855453 [62331255119565671263, 383634630657928331263]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_522_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 117845041088275939327
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327]) 48 = true := by
  decide +kernel

theorem far_prefix_second_numeric_523_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 104485412229994807747, 177917354031751407391]) 14 = true := by
  decide +kernel

theorem far_prefix_second_numeric_524_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 104485412229994807747, 202913604079687311403]) 11 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_516_361
#print axioms far_prefix_second_numeric_517_361
#print axioms far_prefix_second_numeric_518_361
#print axioms far_prefix_second_numeric_519_361
#print axioms far_prefix_second_numeric_520_361
#print axioms far_prefix_second_numeric_521_361
#print axioms far_prefix_second_numeric_522_361
#print axioms far_prefix_second_numeric_523_361
#print axioms far_prefix_second_numeric_524_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
