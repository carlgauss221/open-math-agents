import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_788_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 117845041088275939327
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_789_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 177917354031751407391]) 14 = true := by
  decide +kernel

theorem far_prefix_first_numeric_790_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 202913604079687311403]) 11 = true := by
  decide +kernel

theorem far_prefix_first_numeric_791_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 222800780807521697791]) 42 = true := by
  decide +kernel

theorem far_prefix_first_numeric_792_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 314422407899058274303]) 28 = true := by
  decide +kernel

theorem far_prefix_first_numeric_793_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 342821937246779184127]) 19 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_788_361
#print axioms far_prefix_first_numeric_789_361
#print axioms far_prefix_first_numeric_790_361
#print axioms far_prefix_first_numeric_791_361
#print axioms far_prefix_first_numeric_792_361
#print axioms far_prefix_first_numeric_793_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
