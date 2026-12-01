import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_829_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 222800780807521697791]) 40 = true := by
  decide +kernel

theorem far_prefix_first_numeric_830_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 314422407899058274303]) 26 = true := by
  decide +kernel

theorem far_prefix_first_numeric_831_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 342821937246779184127]) 17 = true := by
  decide +kernel

theorem far_prefix_first_numeric_832_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 383634630657928331263]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_833_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 421232720687428272127]) 30 = true := by
  decide +kernel

theorem far_prefix_first_numeric_834_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 487300670404803166207]) 35 = true := by
  decide +kernel

theorem far_prefix_first_numeric_835_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 498650091216252698623]) 28 = true := by
  decide +kernel

theorem far_prefix_first_numeric_836_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 527497616439822516223
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 527497616439822516223]) 28 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_829_361
#print axioms far_prefix_first_numeric_830_361
#print axioms far_prefix_first_numeric_831_361
#print axioms far_prefix_first_numeric_832_361
#print axioms far_prefix_first_numeric_833_361
#print axioms far_prefix_first_numeric_834_361
#print axioms far_prefix_first_numeric_835_361
#print axioms far_prefix_first_numeric_836_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
