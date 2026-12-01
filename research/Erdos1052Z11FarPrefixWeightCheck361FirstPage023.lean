import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_186_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 487300670404803166207]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_187_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 498650091216252698623]) 68 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_186_361
#print axioms far_prefix_first_numeric_187_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
