import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2443_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 177917354031751407391]) 44 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2444_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 202913604079687311403]) 41 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2445_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 222800780807521697791]) 72 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2446_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 314422407899058274303]) 58 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2447_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 342821937246779184127]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2448_327 :
    farPrefixWeightCheck327 57541523965341613 6 3 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 383634630657928331263]) 97 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2443_327
#print axioms far_prefix_first_numeric_2444_327
#print axioms far_prefix_first_numeric_2445_327
#print axioms far_prefix_first_numeric_2446_327
#print axioms far_prefix_first_numeric_2447_327
#print axioms far_prefix_first_numeric_2448_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
