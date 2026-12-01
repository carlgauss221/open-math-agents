import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_160_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 314422407899058274303
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 222800780807521697791, 314422407899058274303]) 60 = true := by
  decide +kernel

theorem far_prefix_second_numeric_161_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 342821937246779184127
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 222800780807521697791, 342821937246779184127]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_162_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 222800780807521697791, 383634630657928331263]) 99 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_160_361
#print axioms far_prefix_second_numeric_161_361
#print axioms far_prefix_second_numeric_162_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
