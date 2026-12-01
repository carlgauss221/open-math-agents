import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_766_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 222800780807521697791]) 43 = true := by
  decide +kernel

theorem far_prefix_first_numeric_767_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 314422407899058274303]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_768_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 342821937246779184127]) 20 = true := by
  decide +kernel

theorem far_prefix_first_numeric_769_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 383634630657928331263]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_770_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 421232720687428272127]) 33 = true := by
  decide +kernel

theorem far_prefix_first_numeric_771_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 487300670404803166207]) 38 = true := by
  decide +kernel

theorem far_prefix_first_numeric_772_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 498650091216252698623]) 31 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_766_361
#print axioms far_prefix_first_numeric_767_361
#print axioms far_prefix_first_numeric_768_361
#print axioms far_prefix_first_numeric_769_361
#print axioms far_prefix_first_numeric_770_361
#print axioms far_prefix_first_numeric_771_361
#print axioms far_prefix_first_numeric_772_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
