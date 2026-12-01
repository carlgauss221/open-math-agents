import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_637_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 314422407899058274303]) 27 = true := by
  decide +kernel

theorem far_prefix_first_numeric_638_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 342821937246779184127]) 18 = true := by
  decide +kernel

theorem far_prefix_first_numeric_639_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 383634630657928331263]) 66 = true := by
  decide +kernel

theorem far_prefix_first_numeric_640_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 421232720687428272127]) 31 = true := by
  decide +kernel

theorem far_prefix_first_numeric_641_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 487300670404803166207]) 36 = true := by
  decide +kernel

theorem far_prefix_first_numeric_642_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 498650091216252698623]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_643_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 527497616439822516223]) 29 = true := by
  decide +kernel

theorem far_prefix_first_numeric_644_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 574669824898593973831]) 11 = true := by
  decide +kernel

theorem far_prefix_first_numeric_645_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 111400390403704158943
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 104485412229994807747, 111400390403704158943]) 16 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_637_361
#print axioms far_prefix_first_numeric_638_361
#print axioms far_prefix_first_numeric_639_361
#print axioms far_prefix_first_numeric_640_361
#print axioms far_prefix_first_numeric_641_361
#print axioms far_prefix_first_numeric_642_361
#print axioms far_prefix_first_numeric_643_361
#print axioms far_prefix_first_numeric_644_361
#print axioms far_prefix_first_numeric_645_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
