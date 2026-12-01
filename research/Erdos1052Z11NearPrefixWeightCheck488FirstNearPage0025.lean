import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_00111_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 6586324892829310687651 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00112_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 8439961874473915773151 = true := by
  decide +kernel

theorem near_prefix_0_numeric_00113_488 : nearPrefixAtThirdCheck488 57541523965341613 25364273089539473407 117845041088275939327 1684930904856882839551 9803234355525965987071 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_00111_488
#print axioms near_prefix_0_numeric_00112_488
#print axioms near_prefix_0_numeric_00113_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
