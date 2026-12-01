import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_269_327 :
    farPrefixWeightCheck327 57541523965341613 2 7 5185181805469602894847
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 222800780807521697791, 383634630657928331263, 5185181805469602894847]) 182 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_269_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
