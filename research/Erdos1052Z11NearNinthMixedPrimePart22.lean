import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_06_000_checked : mixedBlockCheck 27437936767 0 6 = true := by
  decide +kernel

theorem mixed_rows_06_006_checked : mixedBlockCheck 27437936767 6 7 = true := by
  decide +kernel

theorem mixed_rows_06_013_checked : mixedBlockCheck 27437936767 13 8 = true := by
  decide +kernel

theorem mixed_rows_06_021_checked : mixedBlockCheck 27437936767 21 9 = true := by
  decide +kernel

theorem mixed_rows_06_030_checked : mixedBlockCheck 27437936767 30 10 = true := by
  decide +kernel

theorem mixed_rows_06_040_checked : mixedBlockCheck 27437936767 40 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
