import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_911_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 117845041088275939327
    (prefixProducts 57541523965341613 [104485412229994807747, 117845041088275939327]) 41 = true := by
  decide +kernel

theorem far_prefix_first_numeric_912_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 177917354031751407391
    (prefixProducts 57541523965341613 [104485412229994807747, 177917354031751407391]) 7 = true := by
  decide +kernel

theorem far_prefix_first_numeric_913_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 202913604079687311403
    (prefixProducts 57541523965341613 [104485412229994807747, 202913604079687311403]) 4 = true := by
  decide +kernel

theorem far_prefix_first_numeric_914_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 222800780807521697791
    (prefixProducts 57541523965341613 [104485412229994807747, 222800780807521697791]) 35 = true := by
  decide +kernel

theorem far_prefix_first_numeric_915_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 314422407899058274303
    (prefixProducts 57541523965341613 [104485412229994807747, 314422407899058274303]) 21 = true := by
  decide +kernel

theorem far_prefix_first_numeric_916_361 :
    farPrefixWeightCheck361 57541523965341613 7 2 111400390403704158943
    (prefixProducts 57541523965341613 [111400390403704158943]) 5 = true := by
  decide +kernel

theorem far_prefix_first_numeric_917_361 :
    farPrefixWeightCheck361 57541523965341613 7 2 117845041088275939327
    (prefixProducts 57541523965341613 [117845041088275939327]) 39 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_911_361
#print axioms far_prefix_first_numeric_912_361
#print axioms far_prefix_first_numeric_913_361
#print axioms far_prefix_first_numeric_914_361
#print axioms far_prefix_first_numeric_915_361
#print axioms far_prefix_first_numeric_916_361
#print axioms far_prefix_first_numeric_917_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
