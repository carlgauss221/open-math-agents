import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00807_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00808_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00809_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 222800780807521697791 314422407899058274303 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00810_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 222800780807521697791 342821937246779184127 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00811_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 222800780807521697791 383634630657928331263 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00807_457
#print axioms near_prefix_1_numeric_00808_457
#print axioms near_prefix_1_numeric_00809_457
#print axioms near_prefix_1_numeric_00810_457
#print axioms near_prefix_1_numeric_00811_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
