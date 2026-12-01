import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_548_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1545350439897193424527
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 1545350439897193424527]) 16 = true := by
  decide +kernel

theorem far_prefix_first_numeric_549_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1684930904856882839551
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 1684930904856882839551]) 41 = true := by
  decide +kernel

theorem far_prefix_first_numeric_550_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1729323243444820508671
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 81018465710462545231, 1729323243444820508671]) 30 = true := by
  decide +kernel

theorem far_prefix_first_numeric_551_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 111400390403704158943
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 104485412229994807747, 111400390403704158943]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_552_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 117845041088275939327
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 104485412229994807747, 117845041088275939327]) 49 = true := by
  decide +kernel

theorem far_prefix_first_numeric_553_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 104485412229994807747, 177917354031751407391]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_554_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 104485412229994807747, 202913604079687311403]) 12 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_548_361
#print axioms far_prefix_first_numeric_549_361
#print axioms far_prefix_first_numeric_550_361
#print axioms far_prefix_first_numeric_551_361
#print axioms far_prefix_first_numeric_552_361
#print axioms far_prefix_first_numeric_553_361
#print axioms far_prefix_first_numeric_554_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
