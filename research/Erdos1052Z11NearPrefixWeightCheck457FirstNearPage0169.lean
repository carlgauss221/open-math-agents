import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01027_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 8439961874473915773151 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01028_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 9803234355525965987071 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01029_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 9803234355530954362111 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01027_457
#print axioms near_prefix_0_numeric_01028_457
#print axioms near_prefix_0_numeric_01029_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
