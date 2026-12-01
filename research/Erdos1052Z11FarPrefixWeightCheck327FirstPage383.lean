import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2697_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [81018465710462545231, 104485412229994807747, 202913604079687311403]) 42 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2698_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [81018465710462545231, 104485412229994807747, 222800780807521697791]) 73 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2699_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [81018465710462545231, 104485412229994807747, 314422407899058274303]) 59 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2700_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [81018465710462545231, 104485412229994807747, 342821937246779184127]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2701_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [81018465710462545231, 104485412229994807747, 383634630657928331263]) 98 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2702_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [81018465710462545231, 104485412229994807747, 421232720687428272127]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2703_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 117845041088275939327, 177917354031751407391]) 87 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2697_327
#print axioms far_prefix_first_numeric_2698_327
#print axioms far_prefix_first_numeric_2699_327
#print axioms far_prefix_first_numeric_2700_327
#print axioms far_prefix_first_numeric_2701_327
#print axioms far_prefix_first_numeric_2702_327
#print axioms far_prefix_first_numeric_2703_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
