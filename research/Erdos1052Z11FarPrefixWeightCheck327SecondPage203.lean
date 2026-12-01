import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1392_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 222800780807521697791
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 222800780807521697791]) 76 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1393_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 314422407899058274303
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 314422407899058274303]) 62 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1394_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 342821937246779184127
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 342821937246779184127]) 53 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1395_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 383634630657928331263
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 383634630657928331263]) 101 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1396_327 :
    farPrefixWeightCheck327 57541523968855453 5 4 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 421232720687428272127]) 66 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1392_327
#print axioms far_prefix_second_numeric_1393_327
#print axioms far_prefix_second_numeric_1394_327
#print axioms far_prefix_second_numeric_1395_327
#print axioms far_prefix_second_numeric_1396_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
