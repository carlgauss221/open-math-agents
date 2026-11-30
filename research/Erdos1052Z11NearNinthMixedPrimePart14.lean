import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_03_063_checked : mixedBlockCheck 2618044087 63 11 = true := by
  decide +kernel

theorem mixed_rows_03_074_checked : mixedBlockCheck 2618044087 74 12 = true := by
  decide +kernel

theorem mixed_rows_03_086_checked : mixedBlockCheck 2618044087 86 15 = true := by
  decide +kernel

theorem mixed_rows_03_101_checked : mixedBlockCheck 2618044087 101 16 = true := by
  decide +kernel

theorem mixed_rows_03_117_checked : mixedBlockCheck 2618044087 117 18 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
