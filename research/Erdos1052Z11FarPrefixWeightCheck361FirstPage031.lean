import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_241_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 342821937246779184127]) 18 = true := by
  decide +kernel

theorem far_prefix_first_numeric_242_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 383634630657928331263]) 66 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_241_361
#print axioms far_prefix_first_numeric_242_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
