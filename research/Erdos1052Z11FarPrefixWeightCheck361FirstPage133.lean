import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_819_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 342821937246779184127]) 56 = true := by
  decide +kernel

theorem far_prefix_first_numeric_820_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 383634630657928331263]) 104 = true := by
  decide +kernel

theorem far_prefix_first_numeric_821_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 421232720687428272127]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_822_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 487300670404803166207]) 74 = true := by
  decide +kernel

theorem far_prefix_first_numeric_823_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 498650091216252698623]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_824_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 527497616439822516223]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_825_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 574669824898593973831]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_826_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 648147725985517666303]) 84 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_819_361
#print axioms far_prefix_first_numeric_820_361
#print axioms far_prefix_first_numeric_821_361
#print axioms far_prefix_first_numeric_822_361
#print axioms far_prefix_first_numeric_823_361
#print axioms far_prefix_first_numeric_824_361
#print axioms far_prefix_first_numeric_825_361
#print axioms far_prefix_first_numeric_826_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
