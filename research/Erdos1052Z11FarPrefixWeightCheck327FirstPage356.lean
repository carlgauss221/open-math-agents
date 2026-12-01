import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2553_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 117845041088275939327, 342821937246779184127]) 90 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2553_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
