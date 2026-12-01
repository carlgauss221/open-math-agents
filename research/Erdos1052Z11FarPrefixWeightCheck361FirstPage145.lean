import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_888_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 117845041088275939327
    (prefixProducts 57541523965341613 [81018465710462545231, 104485412229994807747, 117845041088275939327]) 45 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_888_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
