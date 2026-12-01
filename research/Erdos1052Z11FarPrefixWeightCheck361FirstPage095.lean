import Erdos1052Z11FarPrefixWeightTraversal361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

set_option maxRecDepth 32000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem far_prefix_first_numeric_608_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 1684930904856882839551
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 1684930904856882839551]) 109 = true := by
  decide +kernel

theorem far_prefix_first_numeric_609_361 :
    farPrefixWeightCheck361 57541523965341613 3 6 1729323243444820508671
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 222800780807521697791, 1729323243444820508671]) 98 = true := by
  decide +kernel

theorem far_prefix_first_numeric_610_361 :
    farPrefixWeightCheck361 57541523965341613 4 5 314422407899058274303
    (prefixProducts 57541523965341613 [62331255119565671263, 70243201813508792023, 117845041088275939327, 314422407899058274303]) 66 = true := by
  decide +kernel

#print axioms far_prefix_first_numeric_608_361
#print axioms far_prefix_first_numeric_609_361
#print axioms far_prefix_first_numeric_610_361

end OMA.Erdos1052Z11FarPrefixWeightCheck361
