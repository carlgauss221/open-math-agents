import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_3_09_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 342821937246779184127 0 48 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_10_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 383634630657928331263 0 122 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_11_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 487300670404803166207 0 57 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_12_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 527497616439822516223 0 42 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_13_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 574669824898593973831 0 5 = true := by
  decide +kernel

theorem six_prefix_slice_checked_3_14_00 : encodedHeadSliceCheck 57541523968855453 40509232342592651263 648147725985517666303 0 63 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
