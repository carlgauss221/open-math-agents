import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_041_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 1994594657339799240703
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 1994594657339799240703]) 64 = true := by
  decide +kernel

theorem far_prefix_first_numeric_042_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 2190080839788595206463
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 2190080839788595206463]) 51 = true := by
  decide +kernel

theorem far_prefix_first_numeric_043_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 2450808588881491496767
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 2450808588881491496767]) 51 = true := by
  decide +kernel

theorem far_prefix_first_numeric_044_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 2721148123422585257983
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 2721148123422585257983]) 78 = true := by
  decide +kernel

theorem far_prefix_first_numeric_045_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 3011361496229313396223
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 3011361496229313396223]) 54 = true := by
  decide +kernel

theorem far_prefix_first_numeric_046_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 4380161736887551497871
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 4380161736887551497871]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_047_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 4633559988187553595391
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 70243201813508792023, 4633559988187553595391]) 65 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_041_327
#print axioms far_prefix_first_numeric_042_327
#print axioms far_prefix_first_numeric_043_327
#print axioms far_prefix_first_numeric_044_327
#print axioms far_prefix_first_numeric_045_327
#print axioms far_prefix_first_numeric_046_327
#print axioms far_prefix_first_numeric_047_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
