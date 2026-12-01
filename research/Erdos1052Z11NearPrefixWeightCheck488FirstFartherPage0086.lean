import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00510_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 111400390403704158943 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00511_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 111400390403704158943 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00512_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 111400390403704158943 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00513_488 : nearPrefixAtSecondCheck488 57541523965341613 40509232342592651263 111400390403704158943 527497616439822516223 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00510_488
#print axioms near_prefix_1_numeric_00511_488
#print axioms near_prefix_1_numeric_00512_488
#print axioms near_prefix_1_numeric_00513_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
