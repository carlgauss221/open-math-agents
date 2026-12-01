import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_057_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 1729323243444820508671
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1729323243444820508671]) 122 = true := by
  decide +kernel

theorem far_prefix_first_numeric_058_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 1994594657339799240703
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1994594657339799240703]) 123 = true := by
  decide +kernel

theorem far_prefix_first_numeric_059_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 2190080839788595206463
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 2190080839788595206463]) 110 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_057_327
#print axioms far_prefix_first_numeric_058_327
#print axioms far_prefix_first_numeric_059_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
