import Erdos1052Z11NearEighthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_093_checked : blockCheck 93 7 = true := by
  decide +kernel

theorem rows_100_checked : blockCheck 100 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows
