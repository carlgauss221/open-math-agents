import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_876_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 202913604079687311403]) 44 = true := by
  decide +kernel

theorem far_prefix_first_numeric_877_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 222800780807521697791]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_878_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 314422407899058274303]) 61 = true := by
  decide +kernel

theorem far_prefix_first_numeric_879_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 342821937246779184127]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_880_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 383634630657928331263]) 100 = true := by
  decide +kernel

theorem far_prefix_first_numeric_881_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 117845041088275939327, 421232720687428272127]) 65 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_876_361
#print axioms far_prefix_first_numeric_877_361
#print axioms far_prefix_first_numeric_878_361
#print axioms far_prefix_first_numeric_879_361
#print axioms far_prefix_first_numeric_880_361
#print axioms far_prefix_first_numeric_881_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
