import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_130_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 1684930904856882839551
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 1684930904856882839551]) 134 = true := by
  decide +kernel

theorem far_prefix_second_numeric_131_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 1729323243444820508671
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 1729323243444820508671]) 123 = true := by
  decide +kernel

theorem far_prefix_second_numeric_132_361 :
    farPrefixWeightCheck361 57541523968855453 3 6 1994594657339799240703
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 1994594657339799240703]) 124 = true := by
  decide +kernel

theorem far_prefix_second_numeric_133_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 421232720687428272127]) 70 = true := by
  decide +kernel

theorem far_prefix_second_numeric_134_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 117845041088275939327, 487300670404803166207]) 75 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_130_361
#print axioms far_prefix_second_numeric_131_361
#print axioms far_prefix_second_numeric_132_361
#print axioms far_prefix_second_numeric_133_361
#print axioms far_prefix_second_numeric_134_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
