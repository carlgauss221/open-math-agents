import Erdos1052Z11NearSixthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_098_checked : blockCheck 98 18 = true := by
  decide +kernel

theorem rows_116_checked : blockCheck 116 22 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows
