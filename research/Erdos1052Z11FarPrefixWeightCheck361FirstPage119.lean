import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_744_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 202913604079687311403]) 9 = true := by
  decide +kernel

theorem far_prefix_first_numeric_745_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 222800780807521697791]) 40 = true := by
  decide +kernel

theorem far_prefix_first_numeric_746_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 314422407899058274303]) 26 = true := by
  decide +kernel

theorem far_prefix_first_numeric_747_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 342821937246779184127]) 17 = true := by
  decide +kernel

theorem far_prefix_first_numeric_748_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 383634630657928331263]) 65 = true := by
  decide +kernel

theorem far_prefix_first_numeric_749_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 421232720687428272127
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 421232720687428272127]) 30 = true := by
  decide +kernel

theorem far_prefix_first_numeric_750_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 487300670404803166207]) 35 = true := by
  decide +kernel

theorem far_prefix_first_numeric_751_361 :
    farPrefixWeightCheck361 57541523965341613 5 4 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 498650091216252698623]) 28 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_744_361
#print axioms far_prefix_first_numeric_745_361
#print axioms far_prefix_first_numeric_746_361
#print axioms far_prefix_first_numeric_747_361
#print axioms far_prefix_first_numeric_748_361
#print axioms far_prefix_first_numeric_749_361
#print axioms far_prefix_first_numeric_750_361
#print axioms far_prefix_first_numeric_751_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
