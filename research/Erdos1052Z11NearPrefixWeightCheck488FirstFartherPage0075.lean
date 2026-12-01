import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00450_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 104485412229994807747 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00451_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 104485412229994807747 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00452_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 104485412229994807747 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00453_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 104485412229994807747 648147725985517666303 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00450_488
#print axioms near_prefix_1_numeric_00451_488
#print axioms near_prefix_1_numeric_00452_488
#print axioms near_prefix_1_numeric_00453_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
