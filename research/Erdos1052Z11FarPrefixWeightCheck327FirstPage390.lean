import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2753_327 :
    farPrefixWeightCheck327 57541523965341613 7 2 111400390403704158943
    (prefixProducts 57541523965341613 [111400390403704158943]) 39 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2754_327 :
    farPrefixWeightCheck327 57541523965341613 7 2 117845041088275939327
    (prefixProducts 57541523965341613 [117845041088275939327]) 73 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2755_327 :
    farPrefixWeightCheck327 57541523965341613 7 2 177917354031751407391
    (prefixProducts 57541523965341613 [177917354031751407391]) 39 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2756_327 :
    farPrefixWeightCheck327 57541523965341613 7 2 202913604079687311403
    (prefixProducts 57541523965341613 [202913604079687311403]) 36 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2757_327 :
    farPrefixWeightCheck327 57541523965341613 7 2 222800780807521697791
    (prefixProducts 57541523965341613 [222800780807521697791]) 67 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2753_327
#print axioms far_prefix_first_numeric_2754_327
#print axioms far_prefix_first_numeric_2755_327
#print axioms far_prefix_first_numeric_2756_327
#print axioms far_prefix_first_numeric_2757_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
