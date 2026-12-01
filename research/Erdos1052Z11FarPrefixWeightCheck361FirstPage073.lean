import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_492_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 117845041088275939327, 177917354031751407391]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_493_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 111400390403704158943, 117845041088275939327, 202913604079687311403]) 49 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_492_361
#print axioms far_prefix_first_numeric_493_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
