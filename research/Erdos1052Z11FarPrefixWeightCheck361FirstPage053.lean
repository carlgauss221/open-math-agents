import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_377_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 574669824898593973831]) 9 = true := by
  decide +kernel

theorem far_prefix_first_numeric_378_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 648147725985517666303]) 44 = true := by
  decide +kernel

theorem far_prefix_first_numeric_379_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 111400390403704158943
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 111400390403704158943]) 14 = true := by
  decide +kernel

theorem far_prefix_first_numeric_380_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 117845041088275939327
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 117845041088275939327]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_381_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 177917354031751407391]) 14 = true := by
  decide +kernel

theorem far_prefix_first_numeric_382_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 202913604079687311403]) 11 = true := by
  decide +kernel

theorem far_prefix_first_numeric_383_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 222800780807521697791]) 42 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_377_361
#print axioms far_prefix_first_numeric_378_361
#print axioms far_prefix_first_numeric_379_361
#print axioms far_prefix_first_numeric_380_361
#print axioms far_prefix_first_numeric_381_361
#print axioms far_prefix_first_numeric_382_361
#print axioms far_prefix_first_numeric_383_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
