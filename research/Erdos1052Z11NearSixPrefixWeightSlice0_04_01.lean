import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_0_04_01 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 314422407899058274303 61 103 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
