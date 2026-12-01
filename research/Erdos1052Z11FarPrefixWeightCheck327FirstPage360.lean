import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2563_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 222800780807521697791]) 74 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2564_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 314422407899058274303]) 60 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2565_327 :
    farPrefixWeightCheck327 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 342821937246779184127]) 51 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2563_327
#print axioms far_prefix_first_numeric_2564_327
#print axioms far_prefix_first_numeric_2565_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
