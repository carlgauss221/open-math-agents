import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_0_08_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 487300670404803166207 0 117 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_09_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 498650091216252698623 0 84 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_10_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 527497616439822516223 0 72 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_11_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 574669824898593973831 0 6 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_12_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 648147725985517666303 0 105 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_13_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 842465452428012702013 0 6 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
