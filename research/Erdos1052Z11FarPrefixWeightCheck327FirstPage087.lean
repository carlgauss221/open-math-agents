import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_626_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 202913604079687311403, 342821937246779184127]) 54 = true := by
  decide +kernel

theorem far_prefix_first_numeric_627_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 202913604079687311403, 383634630657928331263]) 102 = true := by
  decide +kernel

theorem far_prefix_first_numeric_628_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 421232720687428272127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 202913604079687311403, 421232720687428272127]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_629_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 202913604079687311403, 487300670404803166207]) 72 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_626_327
#print axioms far_prefix_first_numeric_627_327
#print axioms far_prefix_first_numeric_628_327
#print axioms far_prefix_first_numeric_629_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
