import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2125_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 383634630657928331263]) 103 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2126_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 421232720687428272127]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2127_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 487300670404803166207]) 73 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2128_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 498650091216252698623]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2129_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 527497616439822516223]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2130_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 574669824898593973831]) 48 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2125_327
#print axioms far_prefix_first_numeric_2126_327
#print axioms far_prefix_first_numeric_2127_327
#print axioms far_prefix_first_numeric_2128_327
#print axioms far_prefix_first_numeric_2129_327
#print axioms far_prefix_first_numeric_2130_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
