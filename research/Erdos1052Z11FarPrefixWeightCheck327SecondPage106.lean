import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_752_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 921302829984080986111
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 921302829984080986111]) 101 = true := by
  decide +kernel

theorem far_prefix_second_numeric_753_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 935394667426513682431
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 935394667426513682431]) 107 = true := by
  decide +kernel

theorem far_prefix_second_numeric_754_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 942757631008264484863
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 942757631008264484863]) 90 = true := by
  decide +kernel

theorem far_prefix_second_numeric_755_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 1197513616878056488663
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 117845041088275939327, 1197513616878056488663]) 82 = true := by
  decide +kernel

theorem far_prefix_second_numeric_756_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 177917354031751407391, 202913604079687311403]) 47 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_752_327
#print axioms far_prefix_second_numeric_753_327
#print axioms far_prefix_second_numeric_754_327
#print axioms far_prefix_second_numeric_755_327
#print axioms far_prefix_second_numeric_756_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
