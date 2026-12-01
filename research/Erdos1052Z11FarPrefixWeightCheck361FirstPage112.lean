import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_703_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 527497616439822516223]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_704_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 574669824898593973831]) 51 = true := by
  decide +kernel

theorem far_prefix_first_numeric_705_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 648147725985517666303]) 86 = true := by
  decide +kernel

theorem far_prefix_first_numeric_706_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 842465452428012702013]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_707_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 177917354031751407391]) 14 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_703_361
#print axioms far_prefix_first_numeric_704_361
#print axioms far_prefix_first_numeric_705_361
#print axioms far_prefix_first_numeric_706_361
#print axioms far_prefix_first_numeric_707_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
