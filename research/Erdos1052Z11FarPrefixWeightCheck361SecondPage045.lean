import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_319_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 648147725985517666303]) 84 = true := by
  decide +kernel

theorem far_prefix_second_numeric_320_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 891203123142730227457
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 891203123142730227457]) 47 = true := by
  decide +kernel

theorem far_prefix_second_numeric_321_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 921302829984080986111
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 921302829984080986111]) 68 = true := by
  decide +kernel

theorem far_prefix_second_numeric_322_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 935394667426513682431
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 935394667426513682431]) 74 = true := by
  decide +kernel

theorem far_prefix_second_numeric_323_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 942757631008264484863
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 117845041088275939327, 942757631008264484863]) 57 = true := by
  decide +kernel

theorem far_prefix_second_numeric_324_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 177917354031751407391
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 177917354031751407391]) 12 = true := by
  decide +kernel

theorem far_prefix_second_numeric_325_361 :
    farPrefixWeightCheck361 57541523968855453 5 4 202913604079687311403
    (prefixProducts 57541523968855453 [58922351164924629223, 81018465710462545231, 202913604079687311403]) 9 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_319_361
#print axioms far_prefix_second_numeric_320_361
#print axioms far_prefix_second_numeric_321_361
#print axioms far_prefix_second_numeric_322_361
#print axioms far_prefix_second_numeric_323_361
#print axioms far_prefix_second_numeric_324_361
#print axioms far_prefix_second_numeric_325_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
