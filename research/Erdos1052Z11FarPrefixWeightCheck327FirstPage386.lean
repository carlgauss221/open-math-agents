import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2717_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 314422407899058274303]) 62 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2718_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 342821937246779184127]) 53 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2719_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 383634630657928331263]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2720_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 421232720687428272127]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2721_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 177917354031751407391
    (prefixProducts 57541523965341613 [81018465710462545231, 117845041088275939327, 177917354031751407391]) 82 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2717_327
#print axioms far_prefix_first_numeric_2718_327
#print axioms far_prefix_first_numeric_2719_327
#print axioms far_prefix_first_numeric_2720_327
#print axioms far_prefix_first_numeric_2721_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
