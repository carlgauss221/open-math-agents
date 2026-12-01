import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_000_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 17383762203182467708417
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 648147725985517666303, 17383762203182467708417]) 84 = true := by
  decide +kernel

theorem far_prefix_second_numeric_001_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 17520646718308761651703
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 648147725985517666303, 17520646718308761651703]) 86 = true := by
  decide +kernel

theorem far_prefix_second_numeric_002_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 17856397159012483403551
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 648147725985517666303, 17856397159012483403551]) 88 = true := by
  decide +kernel

theorem far_prefix_second_numeric_003_327 :
    farPrefixWeightCheck327 57541523968855453 3 6 18505519322966204489971
    (prefixProducts 57541523968855453 [58922351164924629223, 62331255119565671263, 70243201813508792023, 648147725985517666303, 18505519322966204489971]) 85 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_000_327
#print axioms far_prefix_second_numeric_001_327
#print axioms far_prefix_second_numeric_002_327
#print axioms far_prefix_second_numeric_003_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
