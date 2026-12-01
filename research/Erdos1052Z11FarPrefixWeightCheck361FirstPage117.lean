import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_733_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 117845041088275939327, 222800780807521697791]) 79 = true := by
  decide +kernel

theorem far_prefix_first_numeric_734_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 117845041088275939327, 314422407899058274303]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_735_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 117845041088275939327, 342821937246779184127]) 56 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_733_361
#print axioms far_prefix_first_numeric_734_361
#print axioms far_prefix_first_numeric_735_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
