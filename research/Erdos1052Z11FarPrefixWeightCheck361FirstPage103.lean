import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_646_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 117845041088275939327
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 117845041088275939327]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_647_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 177917354031751407391]) 16 = true := by
  decide +kernel

theorem far_prefix_first_numeric_648_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 202913604079687311403]) 13 = true := by
  decide +kernel

theorem far_prefix_first_numeric_649_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 222800780807521697791]) 44 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_646_361
#print axioms far_prefix_first_numeric_647_361
#print axioms far_prefix_first_numeric_648_361
#print axioms far_prefix_first_numeric_649_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
