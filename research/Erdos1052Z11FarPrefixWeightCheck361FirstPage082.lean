import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_526_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 342821937246779184127]) 13 = true := by
  decide +kernel

theorem far_prefix_first_numeric_527_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 383634630657928331263
    (prefixProducts 57541523965341613 [58922351164924629223, 383634630657928331263]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_528_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 177917354031751407391]) 17 = true := by
  decide +kernel

theorem far_prefix_first_numeric_529_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 202913604079687311403]) 14 = true := by
  decide +kernel

theorem far_prefix_first_numeric_530_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 222800780807521697791]) 45 = true := by
  decide +kernel

theorem far_prefix_first_numeric_531_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 314422407899058274303]) 31 = true := by
  decide +kernel

theorem far_prefix_first_numeric_532_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 342821937246779184127]) 22 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_526_361
#print axioms far_prefix_first_numeric_527_361
#print axioms far_prefix_first_numeric_528_361
#print axioms far_prefix_first_numeric_529_361
#print axioms far_prefix_first_numeric_530_361
#print axioms far_prefix_first_numeric_531_361
#print axioms far_prefix_first_numeric_532_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
