import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1003_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 177917354031751407391
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 81018465710462545231, 177917354031751407391]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1004_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 81018465710462545231, 202913604079687311403]) 48 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1005_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 81018465710462545231, 222800780807521697791, 574669824898593973831]) 82 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1003_327
#print axioms far_prefix_second_numeric_1004_327
#print axioms far_prefix_second_numeric_1005_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
