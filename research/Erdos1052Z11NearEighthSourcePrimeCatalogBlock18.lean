import Erdos1052Z11NearEighthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_290_checked : blockCheck 290 20 = true := by
  decide +kernel

theorem rows_310_checked : blockCheck 310 23 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows
