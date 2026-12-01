import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1600_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 117845041088275939327, 342821937246779184127]) 91 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1601_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 117845041088275939327, 383634630657928331263]) 139 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1600_327
#print axioms far_prefix_first_numeric_1601_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
