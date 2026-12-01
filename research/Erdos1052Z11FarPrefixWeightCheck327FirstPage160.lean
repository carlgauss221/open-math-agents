import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1219_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 202913604079687311403]) 45 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1220_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 222800780807521697791, 314422407899058274303]) 95 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1221_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 222800780807521697791, 342821937246779184127]) 86 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1222_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 104485412229994807747, 222800780807521697791, 383634630657928331263]) 134 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1219_327
#print axioms far_prefix_first_numeric_1220_327
#print axioms far_prefix_first_numeric_1221_327
#print axioms far_prefix_first_numeric_1222_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
