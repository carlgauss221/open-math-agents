import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_265_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 942757631008264484863
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 942757631008264484863]) 56 = true := by
  decide +kernel

theorem far_prefix_second_numeric_266_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 1197513616878056488663
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 1197513616878056488663]) 48 = true := by
  decide +kernel

theorem far_prefix_second_numeric_267_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 177917354031751407391
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 177917354031751407391]) 11 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_265_361
#print axioms far_prefix_second_numeric_266_361
#print axioms far_prefix_second_numeric_267_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
