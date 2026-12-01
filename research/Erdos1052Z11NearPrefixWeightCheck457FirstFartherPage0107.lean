import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00581_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00582_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00583_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00584_457 : nearPrefixAtThirdCheck457 57541523965341613 40509232342592651263 104485412229994807747 202913604079687311403 383634630657928331263 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00581_457
#print axioms near_prefix_1_numeric_00582_457
#print axioms near_prefix_1_numeric_00583_457
#print axioms near_prefix_1_numeric_00584_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
