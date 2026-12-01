import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_195_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1197513616878056488663
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 1197513616878056488663]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_196_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1360574061077725959937
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 1360574061077725959937]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_197_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1371287748987116736511
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 117845041088275939327, 1371287748987116736511]) 59 = true := by
  decide +kernel

theorem far_prefix_first_numeric_198_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 177917354031751407391, 202913604079687311403]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_199_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 177917354031751407391, 222800780807521697791]) 46 = true := by
  decide +kernel

theorem far_prefix_first_numeric_200_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 177917354031751407391, 314422407899058274303]) 32 = true := by
  decide +kernel

theorem far_prefix_first_numeric_201_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 62331255119565671263, 177917354031751407391, 342821937246779184127]) 23 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_195_361
#print axioms far_prefix_first_numeric_196_361
#print axioms far_prefix_first_numeric_197_361
#print axioms far_prefix_first_numeric_198_361
#print axioms far_prefix_first_numeric_199_361
#print axioms far_prefix_first_numeric_200_361
#print axioms far_prefix_first_numeric_201_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
