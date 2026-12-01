import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_054_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 1534538522631621049663
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1534538522631621049663]) 110 = true := by
  decide +kernel

theorem far_prefix_first_numeric_055_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 1545350439897193424527
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1545350439897193424527]) 108 = true := by
  decide +kernel

theorem far_prefix_first_numeric_056_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 1684930904856882839551
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 81018465710462545231, 383634630657928331263, 1684930904856882839551]) 133 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_054_327
#print axioms far_prefix_first_numeric_055_327
#print axioms far_prefix_first_numeric_056_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
