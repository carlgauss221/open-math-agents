import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_04_088_checked : mixedBlockCheck 3429742051 88 16 = true := by
  decide +kernel

theorem mixed_rows_04_104_checked : mixedBlockCheck 3429742051 104 18 = true := by
  decide +kernel

theorem mixed_rows_04_122_checked : mixedBlockCheck 3429742051 122 20 = true := by
  decide +kernel

theorem mixed_rows_04_142_checked : mixedBlockCheck 3429742051 142 24 = true := by
  decide +kernel

theorem mixed_rows_04_166_checked : mixedBlockCheck 3429742051 166 30 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
