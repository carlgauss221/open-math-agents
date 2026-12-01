import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_897_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 177917354031751407391
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 177917354031751407391]) 14 = true := by
  decide +kernel

theorem far_prefix_first_numeric_898_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 202913604079687311403]) 11 = true := by
  decide +kernel

theorem far_prefix_first_numeric_899_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 222800780807521697791]) 42 = true := by
  decide +kernel

theorem far_prefix_first_numeric_900_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 314422407899058274303]) 28 = true := by
  decide +kernel

theorem far_prefix_first_numeric_901_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 342821937246779184127]) 19 = true := by
  decide +kernel

theorem far_prefix_first_numeric_902_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 383634630657928331263]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_903_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [81018465710462545231, 111400390403704158943, 421232720687428272127]) 32 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_897_361
#print axioms far_prefix_first_numeric_898_361
#print axioms far_prefix_first_numeric_899_361
#print axioms far_prefix_first_numeric_900_361
#print axioms far_prefix_first_numeric_901_361
#print axioms far_prefix_first_numeric_902_361
#print axioms far_prefix_first_numeric_903_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
