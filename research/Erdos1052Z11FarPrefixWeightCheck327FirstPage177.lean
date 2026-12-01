import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1385_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 222800780807521697791, 342821937246779184127]) 123 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1386_327 :
    farPrefixWeightCheck327 57541523965341613 2 7 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 222800780807521697791, 383634630657928331263, 421232720687428272127]) 194 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1387_327 :
    farPrefixWeightCheck327 57541523965341613 2 7 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 222800780807521697791, 383634630657928331263, 487300670404803166207]) 199 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1385_327
#print axioms far_prefix_first_numeric_1386_327
#print axioms far_prefix_first_numeric_1387_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
