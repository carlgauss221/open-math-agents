import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_070_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 2450808588881491496767
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 2450808588881491496767]) 18 = true := by
  decide +kernel

theorem far_prefix_first_numeric_071_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 2721148123422585257983
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 2721148123422585257983]) 45 = true := by
  decide +kernel

theorem far_prefix_first_numeric_072_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 3011361496229313396223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 3011361496229313396223]) 21 = true := by
  decide +kernel

theorem far_prefix_first_numeric_073_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 177917354031751407391]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_074_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 202913604079687311403]) 12 = true := by
  decide +kernel

theorem far_prefix_first_numeric_075_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 222800780807521697791]) 43 = true := by
  decide +kernel

theorem far_prefix_first_numeric_076_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 314422407899058274303]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_077_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 104485412229994807747, 342821937246779184127]) 20 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_070_361
#print axioms far_prefix_first_numeric_071_361
#print axioms far_prefix_first_numeric_072_361
#print axioms far_prefix_first_numeric_073_361
#print axioms far_prefix_first_numeric_074_361
#print axioms far_prefix_first_numeric_075_361
#print axioms far_prefix_first_numeric_076_361
#print axioms far_prefix_first_numeric_077_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
