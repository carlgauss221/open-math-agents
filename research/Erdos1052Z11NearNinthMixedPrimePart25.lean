import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_07_044_checked : mixedBlockCheck 165030587263 44 19 = true := by
  decide +kernel

theorem mixed_rows_07_063_checked : mixedBlockCheck 165030587263 63 27 = true := by
  decide +kernel

theorem mixed_rows_07_090_checked : mixedBlockCheck 165030587263 90 41 = true := by
  decide +kernel

theorem mixed_rows_07_131_checked : mixedBlockCheck 165030587263 131 94 = true := by
  decide +kernel

theorem mixed_rows_07_225_checked : mixedBlockCheck 165030587263 225 56 = true := by
  decide +kernel

theorem mixed_rows_08_000_checked : mixedBlockCheck 1965081755647 0 12 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
