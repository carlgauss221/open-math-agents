import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_1882_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 177917354031751407391, 342821937246779184127]) 96 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1883_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 177917354031751407391, 383634630657928331263]) 144 = true := by
  decide +kernel

theorem far_prefix_first_numeric_1884_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 177917354031751407391, 421232720687428272127]) 109 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_1882_327
#print axioms far_prefix_first_numeric_1883_327
#print axioms far_prefix_first_numeric_1884_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
