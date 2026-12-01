import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_718_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 117845041088275939327
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 117845041088275939327]) 51 = true := by
  decide +kernel

theorem far_prefix_first_numeric_719_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 177917354031751407391]) 17 = true := by
  decide +kernel

theorem far_prefix_first_numeric_720_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 202913604079687311403]) 14 = true := by
  decide +kernel

theorem far_prefix_first_numeric_721_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 222800780807521697791]) 45 = true := by
  decide +kernel

theorem far_prefix_first_numeric_722_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 314422407899058274303]) 31 = true := by
  decide +kernel

theorem far_prefix_first_numeric_723_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 342821937246779184127
    (prefixProducts 57541523965341613 [62331255119565671263, 104485412229994807747, 111400390403704158943, 342821937246779184127]) 22 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_718_361
#print axioms far_prefix_first_numeric_719_361
#print axioms far_prefix_first_numeric_720_361
#print axioms far_prefix_first_numeric_721_361
#print axioms far_prefix_first_numeric_722_361
#print axioms far_prefix_first_numeric_723_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
