import Erdos1052Z11NearPrefixWeightTraversal488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)

set_option maxRecDepth 36000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 1000

theorem near_prefix_2_numeric_00323_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 4633559988187553595391 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00324_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00325_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 = true := by
  decide +kernel

theorem near_prefix_2_numeric_00326_488 : nearPrefixAtThirdCheck488 57541523968855453 25364273089539473407 222800780807521697791 342821937246779184127 891203123142730227457 = true := by
  decide +kernel

#print axioms near_prefix_2_numeric_00323_488
#print axioms near_prefix_2_numeric_00324_488
#print axioms near_prefix_2_numeric_00325_488
#print axioms near_prefix_2_numeric_00326_488

end OMA.Erdos1052Z11NearPrefixWeightCheck488
