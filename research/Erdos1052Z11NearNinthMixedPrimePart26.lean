import Erdos1052Z11NearNinthMixedPrimeRows

namespace OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem mixed_rows_08_012_checked : mixedBlockCheck 1965081755647 12 17 = true := by
  decide +kernel

theorem mixed_rows_08_029_checked : mixedBlockCheck 1965081755647 29 25 = true := by
  decide +kernel

theorem mixed_rows_08_054_checked : mixedBlockCheck 1965081755647 54 56 = true := by
  decide +kernel

theorem mixed_rows_08_110_checked : mixedBlockCheck 1965081755647 110 87 = true := by
  decide +kernel

theorem mixed_rows_09_000_checked : mixedBlockCheck 2078764168447 0 13 = true := by
  decide +kernel

theorem mixed_rows_09_013_checked : mixedBlockCheck 2078764168447 13 17 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthMixedPrimeRows
