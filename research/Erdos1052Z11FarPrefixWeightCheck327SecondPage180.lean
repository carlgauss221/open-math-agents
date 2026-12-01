import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_second_numeric_1247_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 648147725985517666303
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 648147725985517666303]) 119 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1248_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 891203123142730227457
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 891203123142730227457]) 82 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1249_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 921302829984080986111
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 921302829984080986111]) 103 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1250_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 935394667426513682431
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 935394667426513682431]) 109 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1251_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 942757631008264484863
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 117845041088275939327, 942757631008264484863]) 92 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1252_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 202913604079687311403
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 177917354031751407391, 202913604079687311403]) 49 = true := by
  decide +kernel

theorem far_prefix_second_numeric_1253_327 :
    farPrefixWeightCheck327 57541523968855453 4 5 222800780807521697791
    (prefixProducts 57541523968855453 [62331255119565671263, 70243201813508792023, 177917354031751407391, 222800780807521697791]) 80 = true := by
  decide +kernel

#print axioms far_prefix_second_numeric_1247_327
#print axioms far_prefix_second_numeric_1248_327
#print axioms far_prefix_second_numeric_1249_327
#print axioms far_prefix_second_numeric_1250_327
#print axioms far_prefix_second_numeric_1251_327
#print axioms far_prefix_second_numeric_1252_327
#print axioms far_prefix_second_numeric_1253_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
