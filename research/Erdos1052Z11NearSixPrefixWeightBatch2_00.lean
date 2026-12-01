import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_2_05_02 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 383634630657928331263 133 104 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_05_03 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 383634630657928331263 237 46 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_06_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 421232720687428272127 0 123 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_07_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 487300670404803166207 0 94 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_08_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 527497616439822516223 0 67 = true := by
  decide +kernel

theorem six_prefix_slice_checked_2_09_00 : encodedHeadSliceCheck 57541523968855453 25364273089539473407 574669824898593973831 0 7 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
