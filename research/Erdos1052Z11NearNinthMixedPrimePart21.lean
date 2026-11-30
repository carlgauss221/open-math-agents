import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_05_095_checked : mixedBlockCheck 16240345087 95 23 = true := by
  decide +kernel

theorem mixed_rows_05_118_checked : mixedBlockCheck 16240345087 118 28 = true := by
  decide +kernel

theorem mixed_rows_05_146_checked : mixedBlockCheck 16240345087 146 33 = true := by
  decide +kernel

theorem mixed_rows_05_179_checked : mixedBlockCheck 16240345087 179 61 = true := by
  decide +kernel

theorem mixed_rows_05_240_checked : mixedBlockCheck 16240345087 240 150 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
