import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_808_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 177917354031751407391, 202913604079687311403]) 87 = true := by
  decide +kernel

theorem far_prefix_second_numeric_809_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 177917354031751407391, 222800780807521697791]) 118 = true := by
  decide +kernel

theorem far_prefix_second_numeric_810_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 177917354031751407391, 314422407899058274303]) 104 = true := by
  decide +kernel

theorem far_prefix_second_numeric_811_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 177917354031751407391, 342821937246779184127]) 95 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_808_327
#print axioms far_prefix_second_numeric_809_327
#print axioms far_prefix_second_numeric_810_327
#print axioms far_prefix_second_numeric_811_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
