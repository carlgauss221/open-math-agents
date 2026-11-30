import Erdos1052Z11NearSeventhSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_000_checked : blockCheck 0 6 = true := by
  decide +kernel

theorem rows_006_checked : blockCheck 6 5 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows
