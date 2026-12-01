import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2633_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 222800780807521697791]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2634_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 314422407899058274303]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2635_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 342821937246779184127]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2636_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 383634630657928331263]) 100 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2637_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 111400390403704158943, 421232720687428272127]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2638_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 177917354031751407391, 202913604079687311403]) 83 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2633_327
#print axioms far_prefix_first_numeric_2634_327
#print axioms far_prefix_first_numeric_2635_327
#print axioms far_prefix_first_numeric_2636_327
#print axioms far_prefix_first_numeric_2637_327
#print axioms far_prefix_first_numeric_2638_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
