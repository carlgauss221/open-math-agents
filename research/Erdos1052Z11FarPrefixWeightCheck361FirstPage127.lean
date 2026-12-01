import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_781_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 177917354031751407391]) 10 = true := by
  decide +kernel

theorem far_prefix_first_numeric_782_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 202913604079687311403]) 7 = true := by
  decide +kernel

theorem far_prefix_first_numeric_783_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 222800780807521697791]) 38 = true := by
  decide +kernel

theorem far_prefix_first_numeric_784_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 314422407899058274303]) 24 = true := by
  decide +kernel

theorem far_prefix_first_numeric_785_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 342821937246779184127]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_786_361 :
    farPrefixWeightCheck361 57541523965341613 6 3 383634630657928331263
    (prefixProducts 57541523965341613 [62331255119565671263, 383634630657928331263]) 63 = true := by
  decide +kernel

theorem far_prefix_first_numeric_787_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 111400390403704158943
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 111400390403704158943]) 14 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_781_361
#print axioms far_prefix_first_numeric_782_361
#print axioms far_prefix_first_numeric_783_361
#print axioms far_prefix_first_numeric_784_361
#print axioms far_prefix_first_numeric_785_361
#print axioms far_prefix_first_numeric_786_361
#print axioms far_prefix_first_numeric_787_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
