import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_03_016_checked : mixedBlockCheck 2618044087 16 6 = true := by
  decide +kernel

theorem mixed_rows_03_022_checked : mixedBlockCheck 2618044087 22 7 = true := by
  decide +kernel

theorem mixed_rows_03_029_checked : mixedBlockCheck 2618044087 29 7 = true := by
  decide +kernel

theorem mixed_rows_03_036_checked : mixedBlockCheck 2618044087 36 8 = true := by
  decide +kernel

theorem mixed_rows_03_044_checked : mixedBlockCheck 2618044087 44 9 = true := by
  decide +kernel

theorem mixed_rows_03_053_checked : mixedBlockCheck 2618044087 53 10 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
