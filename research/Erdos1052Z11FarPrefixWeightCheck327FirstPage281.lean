import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2064_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 222800780807521697791, 421232720687428272127]) 98 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2065_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 222800780807521697791, 487300670404803166207]) 103 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2066_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 222800780807521697791, 498650091216252698623]) 96 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2067_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 222800780807521697791, 527497616439822516223]) 96 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2068_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 222800780807521697791, 574669824898593973831]) 78 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2069_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 222800780807521697791, 648147725985517666303]) 113 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2070_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 314422407899058274303]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2071_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 342821937246779184127]) 52 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2064_327
#print axioms far_prefix_first_numeric_2065_327
#print axioms far_prefix_first_numeric_2066_327
#print axioms far_prefix_first_numeric_2067_327
#print axioms far_prefix_first_numeric_2068_327
#print axioms far_prefix_first_numeric_2069_327
#print axioms far_prefix_first_numeric_2070_327
#print axioms far_prefix_first_numeric_2071_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
