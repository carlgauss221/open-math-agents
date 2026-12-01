import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2420_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 314422407899058274303]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2421_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 342821937246779184127]) 54 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2422_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 383634630657928331263]) 102 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2423_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 421232720687428272127]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2424_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 487300670404803166207]) 72 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2425_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 111400390403704158943, 498650091216252698623]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2426_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 117845041088275939327, 177917354031751407391, 202913604079687311403]) 85 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2420_327
#print axioms far_prefix_first_numeric_2421_327
#print axioms far_prefix_first_numeric_2422_327
#print axioms far_prefix_first_numeric_2423_327
#print axioms far_prefix_first_numeric_2424_327
#print axioms far_prefix_first_numeric_2425_327
#print axioms far_prefix_first_numeric_2426_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
