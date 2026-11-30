import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_04_196_checked : mixedBlockCheck 3429742051 196 40 = true := by
  decide +kernel

theorem mixed_rows_04_236_checked : mixedBlockCheck 3429742051 236 64 = true := by
  decide +kernel

theorem mixed_rows_04_300_checked : mixedBlockCheck 3429742051 300 197 = true := by
  decide +kernel

theorem mixed_rows_05_000_checked : mixedBlockCheck 16240345087 0 6 = true := by
  decide +kernel

theorem mixed_rows_05_006_checked : mixedBlockCheck 16240345087 6 7 = true := by
  decide +kernel

theorem mixed_rows_05_013_checked : mixedBlockCheck 16240345087 13 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
