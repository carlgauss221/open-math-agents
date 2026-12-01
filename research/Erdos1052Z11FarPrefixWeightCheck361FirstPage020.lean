import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_168_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 498650091216252698623]) 126 = true := by
  decide +kernel

theorem far_prefix_first_numeric_169_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 527497616439822516223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 527497616439822516223]) 126 = true := by
  decide +kernel

theorem far_prefix_first_numeric_170_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 574669824898593973831
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 383634630657928331263, 574669824898593973831]) 108 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_168_361
#print axioms far_prefix_first_numeric_169_361
#print axioms far_prefix_first_numeric_170_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
