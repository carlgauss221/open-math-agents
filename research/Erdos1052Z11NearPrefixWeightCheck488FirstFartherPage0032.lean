import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_1_numeric_00191_488 : nearPrefixHeadCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 2721148123422585257983 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00192_488 : nearPrefixHeadCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 383634630657928331263 3011361496229313396223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00193_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 487300670404803166207 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00194_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 498650091216252698623 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00195_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 527497616439822516223 = true := by
  decide +kernel

theorem near_prefix_1_numeric_00196_488 : nearPrefixAtThirdCheck488 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 574669824898593973831 = true := by
  decide +kernel

#print axioms near_prefix_1_numeric_00191_488
#print axioms near_prefix_1_numeric_00192_488
#print axioms near_prefix_1_numeric_00193_488
#print axioms near_prefix_1_numeric_00194_488
#print axioms near_prefix_1_numeric_00195_488
#print axioms near_prefix_1_numeric_00196_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
