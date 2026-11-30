import Erdos1052Z11NearSixthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_047_checked : blockCheck 47 10 = true := by
  decide +kernel

theorem rows_057_checked : blockCheck 57 13 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows
