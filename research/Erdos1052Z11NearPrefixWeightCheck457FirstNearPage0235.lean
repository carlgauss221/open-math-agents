import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01466_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 9803234355530954362111 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01467_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01468_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 842465452428012702013 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01466_457
#print axioms near_prefix_0_numeric_01467_457
#print axioms near_prefix_0_numeric_01468_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
