import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1578_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 117845041088275939327
    (prefixProducts 57541523968855453 [81018465710462545231, 117845041088275939327]) 77 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1579_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 177917354031751407391
    (prefixProducts 57541523968855453 [81018465710462545231, 177917354031751407391]) 43 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1580_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 202913604079687311403
    (prefixProducts 57541523968855453 [81018465710462545231, 202913604079687311403]) 40 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1581_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 222800780807521697791
    (prefixProducts 57541523968855453 [81018465710462545231, 222800780807521697791]) 71 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1582_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 314422407899058274303
    (prefixProducts 57541523968855453 [81018465710462545231, 314422407899058274303]) 57 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1583_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 342821937246779184127
    (prefixProducts 57541523968855453 [81018465710462545231, 342821937246779184127]) 48 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1578_327
#print axioms far_prefix_second_numeric_1579_327
#print axioms far_prefix_second_numeric_1580_327
#print axioms far_prefix_second_numeric_1581_327
#print axioms far_prefix_second_numeric_1582_327
#print axioms far_prefix_second_numeric_1583_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
