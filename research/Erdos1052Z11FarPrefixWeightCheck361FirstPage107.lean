import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_674_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 574669824898593973831]) 17 = true := by
  decide +kernel

theorem far_prefix_first_numeric_675_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 648147725985517666303]) 52 = true := by
  decide +kernel

theorem far_prefix_first_numeric_676_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 842465452428012702013]) 15 = true := by
  decide +kernel

theorem far_prefix_first_numeric_677_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 921302829984080986111
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 921302829984080986111]) 36 = true := by
  decide +kernel

theorem far_prefix_first_numeric_678_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 935394667426513682431
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 935394667426513682431]) 42 = true := by
  decide +kernel

theorem far_prefix_first_numeric_679_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 942757631008264484863
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 111400390403704158943, 942757631008264484863]) 25 = true := by
  decide +kernel

theorem far_prefix_first_numeric_680_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 177917354031751407391
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 177917354031751407391]) 53 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_674_361
#print axioms far_prefix_first_numeric_675_361
#print axioms far_prefix_first_numeric_676_361
#print axioms far_prefix_first_numeric_677_361
#print axioms far_prefix_first_numeric_678_361
#print axioms far_prefix_first_numeric_679_361
#print axioms far_prefix_first_numeric_680_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
