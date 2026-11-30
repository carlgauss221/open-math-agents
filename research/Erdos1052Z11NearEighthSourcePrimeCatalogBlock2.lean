import Erdos1052Z11NearEighthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_008_checked : blockCheck 8 3 = true := by
  decide +kernel

theorem rows_011_checked : blockCheck 11 4 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows
