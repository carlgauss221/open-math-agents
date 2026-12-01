import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1384_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 421232720687428272127]) 105 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1385_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 487300670404803166207]) 110 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1386_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 527497616439822516223]) 103 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1387_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 574669824898593973831]) 85 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1388_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 648147725985517666303]) 120 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1389_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 891203123142730227457
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 891203123142730227457]) 83 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1384_327
#print axioms far_prefix_second_numeric_1385_327
#print axioms far_prefix_second_numeric_1386_327
#print axioms far_prefix_second_numeric_1387_327
#print axioms far_prefix_second_numeric_1388_327
#print axioms far_prefix_second_numeric_1389_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
