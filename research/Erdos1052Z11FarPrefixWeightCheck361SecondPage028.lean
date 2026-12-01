import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_200_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 1729323243444820508671
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 1729323243444820508671]) 28 = true := by
  decide +kernel

theorem far_prefix_second_numeric_201_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 1994594657339799240703
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 1994594657339799240703]) 29 = true := by
  decide +kernel

theorem far_prefix_second_numeric_202_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 177917354031751407391]) 13 = true := by
  decide +kernel

theorem far_prefix_second_numeric_203_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 202913604079687311403]) 10 = true := by
  decide +kernel

theorem far_prefix_second_numeric_204_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 222800780807521697791]) 41 = true := by
  decide +kernel

theorem far_prefix_second_numeric_205_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 314422407899058274303]) 27 = true := by
  decide +kernel

theorem far_prefix_second_numeric_206_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 104485412229994807747, 342821937246779184127]) 18 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_200_361
#print axioms far_prefix_second_numeric_201_361
#print axioms far_prefix_second_numeric_202_361
#print axioms far_prefix_second_numeric_203_361
#print axioms far_prefix_second_numeric_204_361
#print axioms far_prefix_second_numeric_205_361
#print axioms far_prefix_second_numeric_206_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
