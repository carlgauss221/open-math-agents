import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00798_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 177917354031751407391 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00799_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 177917354031751407391 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00800_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 177917354031751407391 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00801_457 : nearPrefixAtSecondCheck457 57541523965341613 40509232342592651263 202913604079687311403 222800780807521697791 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00798_457
#print axioms near_prefix_1_numeric_00799_457
#print axioms near_prefix_1_numeric_00800_457
#print axioms near_prefix_1_numeric_00801_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
