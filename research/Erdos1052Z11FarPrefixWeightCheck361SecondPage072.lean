import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_472_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 383634630657928331263
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 383634630657928331263]) 106 = true := by
  decide +kernel

theorem far_prefix_second_numeric_473_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 421232720687428272127
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 421232720687428272127]) 71 = true := by
  decide +kernel

theorem far_prefix_second_numeric_474_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 487300670404803166207
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 487300670404803166207]) 76 = true := by
  decide +kernel

theorem far_prefix_second_numeric_475_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 527497616439822516223
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 527497616439822516223]) 69 = true := by
  decide +kernel

theorem far_prefix_second_numeric_476_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 574669824898593973831
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 574669824898593973831]) 51 = true := by
  decide +kernel

theorem far_prefix_second_numeric_477_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 648147725985517666303]) 86 = true := by
  decide +kernel

theorem far_prefix_second_numeric_478_361 :
    farPrefixWeightCheck361 57541523968855453 4 5 891203123142730227457
    (prefixProducts 57541523968855453 [62331255119565671263, 81018465710462545231, 117845041088275939327, 891203123142730227457]) 49 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_472_361
#print axioms far_prefix_second_numeric_473_361
#print axioms far_prefix_second_numeric_474_361
#print axioms far_prefix_second_numeric_475_361
#print axioms far_prefix_second_numeric_476_361
#print axioms far_prefix_second_numeric_477_361
#print axioms far_prefix_second_numeric_478_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
