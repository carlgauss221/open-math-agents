import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_252_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 81018465710462545231, 342821937246779184127]) 20 = true := by
  decide +kernel

theorem far_prefix_first_numeric_253_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 81018465710462545231, 383634630657928331263]) 68 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_252_361
#print axioms far_prefix_first_numeric_253_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
