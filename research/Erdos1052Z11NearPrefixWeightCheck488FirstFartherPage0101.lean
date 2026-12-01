import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00565_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 117845041088275939327 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00566_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 117845041088275939327 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00567_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 117845041088275939327 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00568_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 117845041088275939327 648147725985517666303 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00565_488
#print axioms near_prefix_1_numeric_00566_488
#print axioms near_prefix_1_numeric_00567_488
#print axioms near_prefix_1_numeric_00568_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
