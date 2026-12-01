import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00802_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00803_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00804_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00805_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00806_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 498650091216252698623 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00802_457
#print axioms near_prefix_1_numeric_00803_457
#print axioms near_prefix_1_numeric_00804_457
#print axioms near_prefix_1_numeric_00805_457
#print axioms near_prefix_1_numeric_00806_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
