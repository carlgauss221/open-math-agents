import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_152_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 527497616439822516223]) 34 = true := by
  decide +kernel

theorem far_prefix_second_numeric_153_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 574669824898593973831]) 16 = true := by
  decide +kernel

theorem far_prefix_second_numeric_154_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 648147725985517666303]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_155_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 891203123142730227457
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 891203123142730227457]) 14 = true := by
  decide +kernel

theorem far_prefix_second_numeric_156_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 921302829984080986111
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 921302829984080986111]) 35 = true := by
  decide +kernel

theorem far_prefix_second_numeric_157_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 935394667426513682431
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 935394667426513682431]) 41 = true := by
  decide +kernel

theorem far_prefix_second_numeric_158_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 942757631008264484863
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 942757631008264484863]) 24 = true := by
  decide +kernel

theorem far_prefix_second_numeric_159_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 202913604079687311403]) 10 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_152_361
#print axioms far_prefix_second_numeric_153_361
#print axioms far_prefix_second_numeric_154_361
#print axioms far_prefix_second_numeric_155_361
#print axioms far_prefix_second_numeric_156_361
#print axioms far_prefix_second_numeric_157_361
#print axioms far_prefix_second_numeric_158_361
#print axioms far_prefix_second_numeric_159_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
