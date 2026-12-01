import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_853_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 314422407899058274303]) 24 = true := by
  decide +kernel

theorem far_prefix_first_numeric_854_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 342821937246779184127]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_855_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 383634630657928331263]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_856_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 421232720687428272127]) 28 = true := by
  decide +kernel

theorem far_prefix_first_numeric_857_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 117845041088275939327, 177917354031751407391]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_858_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 117845041088275939327, 202913604079687311403]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_859_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 117845041088275939327, 222800780807521697791]) 80 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_853_361
#print axioms far_prefix_first_numeric_854_361
#print axioms far_prefix_first_numeric_855_361
#print axioms far_prefix_first_numeric_856_361
#print axioms far_prefix_first_numeric_857_361
#print axioms far_prefix_first_numeric_858_361
#print axioms far_prefix_first_numeric_859_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
