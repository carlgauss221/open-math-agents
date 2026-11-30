import Erdos1052Z11NearSixthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_138_checked : blockCheck 138 25 = true := by
  decide +kernel

theorem rows_163_checked : blockCheck 163 34 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows
