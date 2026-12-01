import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2160_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 3011361496229313396223
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 117845041088275939327, 3011361496229313396223]) 96 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2161_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 177917354031751407391]) 53 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2162_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 202913604079687311403]) 50 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2160_327
#print axioms far_prefix_first_numeric_2161_327
#print axioms far_prefix_first_numeric_2162_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
