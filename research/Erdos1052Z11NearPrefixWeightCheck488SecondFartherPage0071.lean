import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_3_numeric_00368_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 202913604079687311403 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00369_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 202913604079687311403 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00370_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 202913604079687311403 383634630657928331263 = true := by
  decide +kernel

theorem near_prefix_3_numeric_00371_488 : nearPrefixAtSecondCheck488 57541523968855453 40509232342592651263 202913604079687311403 487300670404803166207 = true := by
  decide +kernel

#print axioms near_prefix_3_numeric_00368_488
#print axioms near_prefix_3_numeric_00369_488
#print axioms near_prefix_3_numeric_00370_488
#print axioms near_prefix_3_numeric_00371_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
