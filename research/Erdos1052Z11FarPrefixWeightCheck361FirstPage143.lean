import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_882_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 177917354031751407391
    (prefixProducts 57541523965341613 [70243201813508792023, 177917354031751407391]) 8 = true := by
  decide +kernel

theorem far_prefix_first_numeric_883_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 202913604079687311403
    (prefixProducts 57541523965341613 [70243201813508792023, 202913604079687311403]) 5 = true := by
  decide +kernel

theorem far_prefix_first_numeric_884_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 222800780807521697791]) 36 = true := by
  decide +kernel

theorem far_prefix_first_numeric_885_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 314422407899058274303]) 22 = true := by
  decide +kernel

theorem far_prefix_first_numeric_886_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 342821937246779184127]) 13 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_882_361
#print axioms far_prefix_first_numeric_883_361
#print axioms far_prefix_first_numeric_884_361
#print axioms far_prefix_first_numeric_885_361
#print axioms far_prefix_first_numeric_886_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
