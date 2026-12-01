import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2019_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 383634630657928331263, 498650091216252698623]) 160 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2020_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 383634630657928331263, 527497616439822516223]) 160 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2021_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 383634630657928331263, 574669824898593973831]) 142 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2019_327
#print axioms far_prefix_first_numeric_2020_327
#print axioms far_prefix_first_numeric_2021_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
