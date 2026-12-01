import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_493_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 648147725985517666303]) 140 = true := by
  decide +kernel

theorem far_prefix_second_numeric_494_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 891203123142730227457
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 891203123142730227457]) 103 = true := by
  decide +kernel

theorem far_prefix_second_numeric_495_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 921302829984080986111
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 921302829984080986111]) 124 = true := by
  decide +kernel

theorem far_prefix_second_numeric_496_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 935394667426513682431
    (prefixProducts 57541523968855453 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263, 935394667426513682431]) 130 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_493_327
#print axioms far_prefix_second_numeric_494_327
#print axioms far_prefix_second_numeric_495_327
#print axioms far_prefix_second_numeric_496_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
