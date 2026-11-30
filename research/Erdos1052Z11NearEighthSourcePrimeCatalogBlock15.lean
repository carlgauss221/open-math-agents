import Erdos1052Z11NearEighthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_192_checked : blockCheck 192 15 = true := by
  decide +kernel

theorem rows_207_checked : blockCheck 207 14 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows
