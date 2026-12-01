import Erdos1052Z11NearSixPrefixWeightTraversal

namespace OMA.Erdos1052Z11NearSixPrefixWeight

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 1024

theorem six_prefix_slice_checked_0_05_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 342821937246779184127 0 92 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_06_01 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 383634630657928331263 45 69 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_06_02 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 383634630657928331263 114 67 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_06_03 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 383634630657928331263 181 108 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_06_04 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 383634630657928331263 289 52 = true := by
  decide +kernel

theorem six_prefix_slice_checked_0_07_00 : encodedHeadSliceCheck 57541523965341613 25364273089539473407 421232720687428272127 0 142 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixPrefixWeight
