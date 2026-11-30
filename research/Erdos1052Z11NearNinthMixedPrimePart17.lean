import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_04_029_checked : mixedBlockCheck 3429742051 29 7 = true := by
  decide +kernel

theorem mixed_rows_04_036_checked : mixedBlockCheck 3429742051 36 8 = true := by
  decide +kernel

theorem mixed_rows_04_044_checked : mixedBlockCheck 3429742051 44 9 = true := by
  decide +kernel

theorem mixed_rows_04_053_checked : mixedBlockCheck 3429742051 53 10 = true := by
  decide +kernel

theorem mixed_rows_04_063_checked : mixedBlockCheck 3429742051 63 12 = true := by
  decide +kernel

theorem mixed_rows_04_075_checked : mixedBlockCheck 3429742051 75 13 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
