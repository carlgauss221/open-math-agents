import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_781_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 2190080839788595206463
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 104485412229994807747, 222800780807521697791, 2190080839788595206463]) 81 = true := by
  decide +kernel

theorem far_prefix_first_numeric_782_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 2450808588881491496767
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 104485412229994807747, 222800780807521697791, 2450808588881491496767]) 81 = true := by
  decide +kernel

theorem far_prefix_first_numeric_783_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 2721148123422585257983
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 104485412229994807747, 222800780807521697791, 2721148123422585257983]) 108 = true := by
  decide +kernel

theorem far_prefix_first_numeric_784_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 104485412229994807747, 314422407899058274303]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_785_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 104485412229994807747, 342821937246779184127]) 52 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_781_327
#print axioms far_prefix_first_numeric_782_327
#print axioms far_prefix_first_numeric_783_327
#print axioms far_prefix_first_numeric_784_327
#print axioms far_prefix_first_numeric_785_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
