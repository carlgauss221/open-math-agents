import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_918_361 :
    farPrefixWeightCheck361 57541523965341613 7 2 177917354031751407391
    (prefixProducts 57541523965341613 [177917354031751407391]) 5 = true := by
  decide +kernel

theorem far_prefix_first_numeric_919_361 :
    farPrefixWeightCheck361 57541523965341613 7 2 202913604079687311403
    (prefixProducts 57541523965341613 [202913604079687311403]) 2 = true := by
  decide +kernel

theorem far_prefix_first_numeric_920_361 :
    farPrefixWeightCheck361 57541523965341613 7 2 222800780807521697791
    (prefixProducts 57541523965341613 [222800780807521697791]) 33 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_918_361
#print axioms far_prefix_first_numeric_919_361
#print axioms far_prefix_first_numeric_920_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
