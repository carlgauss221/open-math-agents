import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_091_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 222800780807521697791, 383634630657928331263]) 138 = true := by
  decide +kernel

theorem far_prefix_second_numeric_092_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 222800780807521697791, 421232720687428272127]) 103 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_091_361
#print axioms far_prefix_second_numeric_092_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
