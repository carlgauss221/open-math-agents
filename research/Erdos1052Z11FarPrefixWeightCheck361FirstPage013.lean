import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_116_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1545350439897193424527
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 111400390403704158943, 1545350439897193424527]) 17 = true := by
  decide +kernel

theorem far_prefix_first_numeric_117_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 177917354031751407391]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_118_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 202913604079687311403]) 49 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_116_361
#print axioms far_prefix_first_numeric_117_361
#print axioms far_prefix_first_numeric_118_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
