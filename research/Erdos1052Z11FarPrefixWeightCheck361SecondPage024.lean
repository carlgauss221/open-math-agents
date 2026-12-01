import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_173_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 342821937246779184127]) 18 = true := by
  decide +kernel

theorem far_prefix_second_numeric_174_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 383634630657928331263]) 66 = true := by
  decide +kernel

theorem far_prefix_second_numeric_175_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 421232720687428272127]) 31 = true := by
  decide +kernel

theorem far_prefix_second_numeric_176_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 487300670404803166207]) 36 = true := by
  decide +kernel

theorem far_prefix_second_numeric_177_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 527497616439822516223]) 29 = true := by
  decide +kernel

theorem far_prefix_second_numeric_178_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 574669824898593973831]) 11 = true := by
  decide +kernel

theorem far_prefix_second_numeric_179_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 648147725985517666303]) 46 = true := by
  decide +kernel

theorem far_prefix_second_numeric_180_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 202913604079687311403]) 12 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_173_361
#print axioms far_prefix_second_numeric_174_361
#print axioms far_prefix_second_numeric_175_361
#print axioms far_prefix_second_numeric_176_361
#print axioms far_prefix_second_numeric_177_361
#print axioms far_prefix_second_numeric_178_361
#print axioms far_prefix_second_numeric_179_361
#print axioms far_prefix_second_numeric_180_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
