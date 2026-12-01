import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00812_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 222800780807521697791 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00813_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 222800780807521697791 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00814_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 222800780807521697791 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00815_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 222800780807521697791 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00816_457 : nearPrefixAtFirstCheck457 57541523965341613 40509232342592651263 314422407899058274303 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00812_457
#print axioms near_prefix_1_numeric_00813_457
#print axioms near_prefix_1_numeric_00814_457
#print axioms near_prefix_1_numeric_00815_457
#print axioms near_prefix_1_numeric_00816_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
