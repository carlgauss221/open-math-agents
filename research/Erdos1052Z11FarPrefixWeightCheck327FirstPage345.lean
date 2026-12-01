import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2488_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 111400390403704158943, 117845041088275939327, 342821937246779184127]) 95 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2489_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 111400390403704158943, 117845041088275939327, 383634630657928331263]) 143 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2490_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 111400390403704158943, 117845041088275939327, 421232720687428272127]) 108 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2488_327
#print axioms far_prefix_first_numeric_2489_327
#print axioms far_prefix_first_numeric_2490_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
