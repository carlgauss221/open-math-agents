import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_771_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 421232720687428272127]) 65 = true := by
  decide +kernel

theorem far_prefix_second_numeric_772_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 487300670404803166207]) 70 = true := by
  decide +kernel

theorem far_prefix_second_numeric_773_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 527497616439822516223]) 63 = true := by
  decide +kernel

theorem far_prefix_second_numeric_774_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 574669824898593973831]) 45 = true := by
  decide +kernel

theorem far_prefix_second_numeric_775_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 202913604079687311403, 648147725985517666303]) 80 = true := by
  decide +kernel

theorem far_prefix_second_numeric_776_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 314422407899058274303]) 92 = true := by
  decide +kernel

theorem far_prefix_second_numeric_777_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 222800780807521697791, 342821937246779184127]) 83 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_771_327
#print axioms far_prefix_second_numeric_772_327
#print axioms far_prefix_second_numeric_773_327
#print axioms far_prefix_second_numeric_774_327
#print axioms far_prefix_second_numeric_775_327
#print axioms far_prefix_second_numeric_776_327
#print axioms far_prefix_second_numeric_777_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
