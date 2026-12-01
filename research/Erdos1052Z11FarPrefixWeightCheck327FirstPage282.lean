import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2072_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 383634630657928331263]) 100 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2073_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 421232720687428272127]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2074_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 487300670404803166207]) 70 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2075_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 498650091216252698623]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2076_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 527497616439822516223]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2077_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 574669824898593973831]) 45 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2078_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 111400390403704158943
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 111400390403704158943]) 50 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2072_327
#print axioms far_prefix_first_numeric_2073_327
#print axioms far_prefix_first_numeric_2074_327
#print axioms far_prefix_first_numeric_2075_327
#print axioms far_prefix_first_numeric_2076_327
#print axioms far_prefix_first_numeric_2077_327
#print axioms far_prefix_first_numeric_2078_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
