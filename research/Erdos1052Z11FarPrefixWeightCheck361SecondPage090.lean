import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_576_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 117845041088275939327
    (prefixProducts 57541523968855453 [81018465710462545231, 117845041088275939327]) 43 = true := by
  decide +kernel

theorem far_prefix_second_numeric_577_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 177917354031751407391
    (prefixProducts 57541523968855453 [81018465710462545231, 177917354031751407391]) 9 = true := by
  decide +kernel

theorem far_prefix_second_numeric_578_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 202913604079687311403
    (prefixProducts 57541523968855453 [81018465710462545231, 202913604079687311403]) 6 = true := by
  decide +kernel

theorem far_prefix_second_numeric_579_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 222800780807521697791
    (prefixProducts 57541523968855453 [81018465710462545231, 222800780807521697791]) 37 = true := by
  decide +kernel

theorem far_prefix_second_numeric_580_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 314422407899058274303
    (prefixProducts 57541523968855453 [81018465710462545231, 314422407899058274303]) 23 = true := by
  decide +kernel

theorem far_prefix_second_numeric_581_361 :
    farPrefixWeightCheck361 57541523968855453 6 3 342821937246779184127
    (prefixProducts 57541523968855453 [81018465710462545231, 342821937246779184127]) 14 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_576_361
#print axioms far_prefix_second_numeric_577_361
#print axioms far_prefix_second_numeric_578_361
#print axioms far_prefix_second_numeric_579_361
#print axioms far_prefix_second_numeric_580_361
#print axioms far_prefix_second_numeric_581_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
