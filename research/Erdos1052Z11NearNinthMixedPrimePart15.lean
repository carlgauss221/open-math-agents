import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_03_135_checked : mixedBlockCheck 2618044087 135 21 = true := by
  decide +kernel

theorem mixed_rows_03_156_checked : mixedBlockCheck 2618044087 156 25 = true := by
  decide +kernel

theorem mixed_rows_03_181_checked : mixedBlockCheck 2618044087 181 32 = true := by
  decide +kernel

theorem mixed_rows_03_213_checked : mixedBlockCheck 2618044087 213 41 = true := by
  decide +kernel

theorem mixed_rows_03_254_checked : mixedBlockCheck 2618044087 254 65 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
