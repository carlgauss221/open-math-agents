import Erdos1052Z11NearPrefixWeightTraversal457

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_0_numeric_01895_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 498650091216252698623 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01896_457 : nearPrefixAtThirdCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_0_numeric_01897_457 : nearPrefixHeadCheck457 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 842465452428012702013 = true := by
  decide +kernel

#print axioms near_prefix_0_numeric_01895_457
#print axioms near_prefix_0_numeric_01896_457
#print axioms near_prefix_0_numeric_01897_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
