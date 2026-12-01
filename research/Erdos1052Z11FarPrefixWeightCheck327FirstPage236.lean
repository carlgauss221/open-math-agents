import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1699_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 498650091216252698623]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1700_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 527497616439822516223]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1701_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 574669824898593973831]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1702_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 648147725985517666303]) 84 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1699_327
#print axioms far_prefix_first_numeric_1700_327
#print axioms far_prefix_first_numeric_1701_327
#print axioms far_prefix_first_numeric_1702_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
