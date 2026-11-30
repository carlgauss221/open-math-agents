import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_09_030_checked : mixedBlockCheck 2078764168447 30 26 = true := by
  decide +kernel

theorem mixed_rows_09_056_checked : mixedBlockCheck 2078764168447 56 57 = true := by
  decide +kernel

theorem mixed_rows_09_113_checked : mixedBlockCheck 2078764168447 113 84 = true := by
  decide +kernel

theorem mixed_rows_10_000_checked : mixedBlockCheck 237406436816383 0 78 = true := by
  decide +kernel

theorem mixed_rows_11_000_checked : mixedBlockCheck 599713149831883 0 62 = true := by
  decide +kernel

theorem mixed_rows_12_000_checked : mixedBlockCheck 28770761984442367 0 20 = true := by
  decide +kernel

theorem mixed_rows_13_000_checked : mixedBlockCheck 57541523965341613 0 14 = true := by
  decide +kernel

theorem mixed_rows_14_000_checked : mixedBlockCheck 57541523968855453 0 14 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
