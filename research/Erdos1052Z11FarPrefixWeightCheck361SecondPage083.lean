import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_545_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 177917354031751407391
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 177917354031751407391]) 12 = true := by
  decide +kernel

theorem far_prefix_second_numeric_546_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 202913604079687311403
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 202913604079687311403]) 9 = true := by
  decide +kernel

theorem far_prefix_second_numeric_547_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 222800780807521697791]) 40 = true := by
  decide +kernel

theorem far_prefix_second_numeric_548_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [70243201813508792023, 81018465710462545231, 314422407899058274303]) 26 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_545_361
#print axioms far_prefix_second_numeric_546_361
#print axioms far_prefix_second_numeric_547_361
#print axioms far_prefix_second_numeric_548_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
