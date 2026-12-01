import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_870_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 222800780807521697791]) 41 = true := by
  decide +kernel

theorem far_prefix_first_numeric_871_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 314422407899058274303]) 27 = true := by
  decide +kernel

theorem far_prefix_first_numeric_872_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 342821937246779184127]) 18 = true := by
  decide +kernel

theorem far_prefix_first_numeric_873_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 383634630657928331263]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_874_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 421232720687428272127]) 31 = true := by
  decide +kernel

theorem far_prefix_first_numeric_875_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 177917354031751407391
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 177917354031751407391]) 47 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_870_361
#print axioms far_prefix_first_numeric_871_361
#print axioms far_prefix_first_numeric_872_361
#print axioms far_prefix_first_numeric_873_361
#print axioms far_prefix_first_numeric_874_361
#print axioms far_prefix_first_numeric_875_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
