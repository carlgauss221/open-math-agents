import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_563_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 177917354031751407391
    (prefixProducts 57541523968855453 [70243201813508792023, 177917354031751407391]) 8 = true := by
  decide +kernel

theorem far_prefix_second_numeric_564_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 202913604079687311403
    (prefixProducts 57541523968855453 [70243201813508792023, 202913604079687311403]) 5 = true := by
  decide +kernel

theorem far_prefix_second_numeric_565_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 222800780807521697791
    (prefixProducts 57541523968855453 [70243201813508792023, 222800780807521697791]) 36 = true := by
  decide +kernel

theorem far_prefix_second_numeric_566_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 314422407899058274303
    (prefixProducts 57541523968855453 [70243201813508792023, 314422407899058274303]) 22 = true := by
  decide +kernel

theorem far_prefix_second_numeric_567_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 342821937246779184127
    (prefixProducts 57541523968855453 [70243201813508792023, 342821937246779184127]) 13 = true := by
  decide +kernel

theorem far_prefix_second_numeric_568_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 117845041088275939327
    (prefixProducts 57541523968855453 [81018465710462545231, 104485412229994807747, 117845041088275939327]) 45 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_563_361
#print axioms far_prefix_second_numeric_564_361
#print axioms far_prefix_second_numeric_565_361
#print axioms far_prefix_second_numeric_566_361
#print axioms far_prefix_second_numeric_567_361
#print axioms far_prefix_second_numeric_568_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
