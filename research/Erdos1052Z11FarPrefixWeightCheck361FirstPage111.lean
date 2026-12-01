import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_699_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 383634630657928331263]) 106 = true := by
  decide +kernel

theorem far_prefix_first_numeric_700_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 421232720687428272127]) 71 = true := by
  decide +kernel

theorem far_prefix_first_numeric_701_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 487300670404803166207]) 76 = true := by
  decide +kernel

theorem far_prefix_first_numeric_702_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 498650091216252698623]) 69 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_699_361
#print axioms far_prefix_first_numeric_700_361
#print axioms far_prefix_first_numeric_701_361
#print axioms far_prefix_first_numeric_702_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
