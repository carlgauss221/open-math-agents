import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_415_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 202913604079687311403]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_416_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 314422407899058274303
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 222800780807521697791, 314422407899058274303]) 98 = true := by
  decide +kernel

theorem far_prefix_first_numeric_417_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [58922351164924629223, 81018465710462545231, 117845041088275939327, 222800780807521697791, 342821937246779184127]) 89 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_415_361
#print axioms far_prefix_first_numeric_416_361
#print axioms far_prefix_first_numeric_417_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
