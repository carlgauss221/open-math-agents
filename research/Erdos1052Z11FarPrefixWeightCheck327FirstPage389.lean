import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2744_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [104485412229994807747, 111400390403704158943, 222800780807521697791]) 74 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2745_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [104485412229994807747, 111400390403704158943, 314422407899058274303]) 60 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2746_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [104485412229994807747, 111400390403704158943, 342821937246779184127]) 51 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2747_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [104485412229994807747, 111400390403704158943, 383634630657928331263]) 99 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2748_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 117845041088275939327
    (prefixProducts 57541523965341613 [104485412229994807747, 117845041088275939327]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2749_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 177917354031751407391
    (prefixProducts 57541523965341613 [104485412229994807747, 177917354031751407391]) 41 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2750_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 202913604079687311403
    (prefixProducts 57541523965341613 [104485412229994807747, 202913604079687311403]) 38 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2751_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 222800780807521697791
    (prefixProducts 57541523965341613 [104485412229994807747, 222800780807521697791]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2752_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 314422407899058274303
    (prefixProducts 57541523965341613 [104485412229994807747, 314422407899058274303]) 55 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2744_327
#print axioms far_prefix_first_numeric_2745_327
#print axioms far_prefix_first_numeric_2746_327
#print axioms far_prefix_first_numeric_2747_327
#print axioms far_prefix_first_numeric_2748_327
#print axioms far_prefix_first_numeric_2749_327
#print axioms far_prefix_first_numeric_2750_327
#print axioms far_prefix_first_numeric_2751_327
#print axioms far_prefix_first_numeric_2752_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
