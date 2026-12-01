import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_2_00_01 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 117845041088275939327 94 75 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
