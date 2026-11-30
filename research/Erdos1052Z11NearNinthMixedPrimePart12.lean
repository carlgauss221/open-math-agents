import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_02_236_checked : mixedBlockCheck 2147483647 236 54 = true := by
  decide +kernel

theorem mixed_rows_02_290_checked : mixedBlockCheck 2147483647 290 106 = true := by
  decide +kernel

theorem mixed_rows_02_396_checked : mixedBlockCheck 2147483647 396 134 = true := by
  decide +kernel

theorem mixed_rows_03_000_checked : mixedBlockCheck 2618044087 0 5 = true := by
  decide +kernel

theorem mixed_rows_03_005_checked : mixedBlockCheck 2618044087 5 5 = true := by
  decide +kernel

theorem mixed_rows_03_010_checked : mixedBlockCheck 2618044087 10 6 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
