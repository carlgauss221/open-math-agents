import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_569_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 177917354031751407391
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 177917354031751407391]) 11 = true := by
  decide +kernel

theorem far_prefix_second_numeric_570_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 202913604079687311403
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 202913604079687311403]) 8 = true := by
  decide +kernel

theorem far_prefix_second_numeric_571_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 222800780807521697791]) 39 = true := by
  decide +kernel

theorem far_prefix_second_numeric_572_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 314422407899058274303]) 25 = true := by
  decide +kernel

theorem far_prefix_second_numeric_573_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 342821937246779184127]) 16 = true := by
  decide +kernel

theorem far_prefix_second_numeric_574_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 383634630657928331263]) 64 = true := by
  decide +kernel

theorem far_prefix_second_numeric_575_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 421232720687428272127]) 29 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_569_361
#print axioms far_prefix_second_numeric_570_361
#print axioms far_prefix_second_numeric_571_361
#print axioms far_prefix_second_numeric_572_361
#print axioms far_prefix_second_numeric_573_361
#print axioms far_prefix_second_numeric_574_361
#print axioms far_prefix_second_numeric_575_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
