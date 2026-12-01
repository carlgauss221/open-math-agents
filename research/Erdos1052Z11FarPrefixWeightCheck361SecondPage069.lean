import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_466_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 942757631008264484863
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 104485412229994807747, 942757631008264484863]) 22 = true := by
  decide +kernel

theorem far_prefix_second_numeric_467_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 177917354031751407391]) 53 = true := by
  decide +kernel

theorem far_prefix_second_numeric_468_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 202913604079687311403]) 50 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_466_361
#print axioms far_prefix_second_numeric_467_361
#print axioms far_prefix_second_numeric_468_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
