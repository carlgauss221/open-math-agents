import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_1_11_01 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 383634630657928331263 99 56 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_12_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 487300670404803166207 0 77 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_13_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 498650091216252698623 0 57 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_14_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 527497616439822516223 0 47 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_15_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 574669824898593973831 0 5 = true := by
  decide +kernel

theorem six_prefix_slice_checked_1_16_00 : encodedHeadSliceCheck 57541523965341613 40509232342592651263 648147725985517666303 0 75 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
