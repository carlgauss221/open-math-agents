import Erdos1052Z11NearSixthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_013_checked : blockCheck 13 8 = true := by
  decide +kernel

theorem rows_021_checked : blockCheck 21 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows
