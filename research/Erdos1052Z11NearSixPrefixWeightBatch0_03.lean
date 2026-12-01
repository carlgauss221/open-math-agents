import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_0_20_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 1545350439897193424527 0 2 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_21_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 1684930904856882839551 0 10 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_22_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 1729323243444820508671 0 1 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_23_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 1994594657339799240703 0 2 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
