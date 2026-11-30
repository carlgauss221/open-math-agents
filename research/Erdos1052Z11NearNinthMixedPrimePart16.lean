import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_03_319_checked : mixedBlockCheck 2618044087 319 192 = true := by
  decide +kernel

theorem mixed_rows_04_000_checked : mixedBlockCheck 3429742051 0 5 = true := by
  decide +kernel

theorem mixed_rows_04_005_checked : mixedBlockCheck 3429742051 5 5 = true := by
  decide +kernel

theorem mixed_rows_04_010_checked : mixedBlockCheck 3429742051 10 6 = true := by
  decide +kernel

theorem mixed_rows_04_016_checked : mixedBlockCheck 3429742051 16 6 = true := by
  decide +kernel

theorem mixed_rows_04_022_checked : mixedBlockCheck 3429742051 22 7 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
