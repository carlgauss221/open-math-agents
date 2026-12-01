import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_353_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 648147725985517666303]) 83 = true := by
  decide +kernel

theorem far_prefix_first_numeric_354_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 842465452428012702013]) 46 = true := by
  decide +kernel

theorem far_prefix_first_numeric_355_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 921302829984080986111
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 921302829984080986111]) 67 = true := by
  decide +kernel

theorem far_prefix_first_numeric_356_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 935394667426513682431
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 935394667426513682431]) 73 = true := by
  decide +kernel

theorem far_prefix_first_numeric_357_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 942757631008264484863
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 942757631008264484863]) 56 = true := by
  decide +kernel

theorem far_prefix_first_numeric_358_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 1197513616878056488663
    (prefixProducts 57541523965341613 [58922351164924629223, 70243201813508792023, 117845041088275939327, 1197513616878056488663]) 48 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_353_361
#print axioms far_prefix_first_numeric_354_361
#print axioms far_prefix_first_numeric_355_361
#print axioms far_prefix_first_numeric_356_361
#print axioms far_prefix_first_numeric_357_361
#print axioms far_prefix_first_numeric_358_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
