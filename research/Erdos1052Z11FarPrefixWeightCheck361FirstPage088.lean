import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_570_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 117845041088275939327
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 111400390403704158943, 117845041088275939327]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_571_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 111400390403704158943, 177917354031751407391]) 18 = true := by
  decide +kernel

theorem far_prefix_first_numeric_572_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 111400390403704158943, 202913604079687311403]) 15 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_570_361
#print axioms far_prefix_first_numeric_571_361
#print axioms far_prefix_first_numeric_572_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
