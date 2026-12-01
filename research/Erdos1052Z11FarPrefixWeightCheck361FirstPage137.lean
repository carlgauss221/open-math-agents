import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_838_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 117845041088275939327, 177917354031751407391]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_839_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 117845041088275939327, 202913604079687311403]) 46 = true := by
  decide +kernel

theorem far_prefix_first_numeric_840_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 117845041088275939327, 222800780807521697791]) 77 = true := by
  decide +kernel

theorem far_prefix_first_numeric_841_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 117845041088275939327, 314422407899058274303]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_842_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 104485412229994807747, 117845041088275939327, 342821937246779184127]) 54 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_838_361
#print axioms far_prefix_first_numeric_839_361
#print axioms far_prefix_first_numeric_840_361
#print axioms far_prefix_first_numeric_841_361
#print axioms far_prefix_first_numeric_842_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
