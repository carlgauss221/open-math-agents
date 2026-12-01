import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_997_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 177917354031751407391
    (prefixProducts 57541523968855453 [58922351164924629223, 177917354031751407391]) 42 = true := by
  decide +kernel

theorem far_prefix_second_numeric_998_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 202913604079687311403]) 39 = true := by
  decide +kernel

theorem far_prefix_second_numeric_999_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 222800780807521697791
    (prefixProducts 57541523968855453 [58922351164924629223, 222800780807521697791]) 70 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1000_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 314422407899058274303]) 56 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1001_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 342821937246779184127]) 47 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1002_327 :
    farPrefixWeightCheck327 57541523968855453 6 3 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 383634630657928331263]) 95 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_997_327
#print axioms far_prefix_second_numeric_998_327
#print axioms far_prefix_second_numeric_999_327
#print axioms far_prefix_second_numeric_1000_327
#print axioms far_prefix_second_numeric_1001_327
#print axioms far_prefix_second_numeric_1002_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
