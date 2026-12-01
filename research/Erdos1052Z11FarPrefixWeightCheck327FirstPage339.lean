import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2449_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 111400390403704158943
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 111400390403704158943]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2450_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 314422407899058274303
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327, 314422407899058274303]) 101 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2451_327 :
    farPrefixWeightCheck327 57541523965341613 3 6 342821937246779184127
    (prefixProducts 57541523965341613 [70243201813508792023, 81018465710462545231, 104485412229994807747, 117845041088275939327, 342821937246779184127]) 92 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2449_327
#print axioms far_prefix_first_numeric_2450_327
#print axioms far_prefix_first_numeric_2451_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
