import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_625_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 487300670404803166207
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 487300670404803166207]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_626_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 498650091216252698623
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 498650091216252698623]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_627_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 527497616439822516223]) 68 = true := by
  decide +kernel

theorem far_prefix_first_numeric_628_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 574669824898593973831]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_629_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 648147725985517666303]) 85 = true := by
  decide +kernel

theorem far_prefix_first_numeric_630_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 842465452428012702013]) 48 = true := by
  decide +kernel

theorem far_prefix_first_numeric_631_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 921302829984080986111
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 921302829984080986111]) 69 = true := by
  decide +kernel

theorem far_prefix_first_numeric_632_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 935394667426513682431
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 935394667426513682431]) 75 = true := by
  decide +kernel

theorem far_prefix_first_numeric_633_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 942757631008264484863
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 942757631008264484863]) 58 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_625_361
#print axioms far_prefix_first_numeric_626_361
#print axioms far_prefix_first_numeric_627_361
#print axioms far_prefix_first_numeric_628_361
#print axioms far_prefix_first_numeric_629_361
#print axioms far_prefix_first_numeric_630_361
#print axioms far_prefix_first_numeric_631_361
#print axioms far_prefix_first_numeric_632_361
#print axioms far_prefix_first_numeric_633_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
