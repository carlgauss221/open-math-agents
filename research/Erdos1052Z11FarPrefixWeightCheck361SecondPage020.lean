import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_145_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 202913604079687311403]) 15 = true := by
  decide +kernel

theorem far_prefix_second_numeric_146_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 222800780807521697791]) 46 = true := by
  decide +kernel

theorem far_prefix_second_numeric_147_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 314422407899058274303]) 32 = true := by
  decide +kernel

theorem far_prefix_second_numeric_148_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 342821937246779184127]) 23 = true := by
  decide +kernel

theorem far_prefix_second_numeric_149_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 383634630657928331263]) 71 = true := by
  decide +kernel

theorem far_prefix_second_numeric_150_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 421232720687428272127]) 36 = true := by
  decide +kernel

theorem far_prefix_second_numeric_151_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 177917354031751407391, 487300670404803166207]) 41 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_145_361
#print axioms far_prefix_second_numeric_146_361
#print axioms far_prefix_second_numeric_147_361
#print axioms far_prefix_second_numeric_148_361
#print axioms far_prefix_second_numeric_149_361
#print axioms far_prefix_second_numeric_150_361
#print axioms far_prefix_second_numeric_151_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
