import Erdos1052Z11FarPrefixWeightTraversal327

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_2274_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 527497616439822516223
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 527497616439822516223]) 103 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2275_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 574669824898593973831
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 574669824898593973831]) 85 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2276_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 648147725985517666303
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 648147725985517666303]) 120 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2277_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 842465452428012702013
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 117845041088275939327, 842465452428012702013]) 83 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2278_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 202913604079687311403
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 177917354031751407391, 202913604079687311403]) 50 = true := by
  decide +kernel

theorem far_prefix_first_numeric_2279_327 :
    farPrefixWeightCheck327 57541523965341613 4 5 222800780807521697791
    (prefixProducts 57541523965341613 [62331255119565671263, 81018465710462545231, 177917354031751407391, 222800780807521697791]) 81 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_2274_327
#print axioms far_prefix_first_numeric_2275_327
#print axioms far_prefix_first_numeric_2276_327
#print axioms far_prefix_first_numeric_2277_327
#print axioms far_prefix_first_numeric_2278_327
#print axioms far_prefix_first_numeric_2279_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
