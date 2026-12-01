import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00602_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00603_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00604_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00605_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 104485412229994807747 498650091216252698623 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00602_457
#print axioms near_prefix_1_numeric_00603_457
#print axioms near_prefix_1_numeric_00604_457
#print axioms near_prefix_1_numeric_00605_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
