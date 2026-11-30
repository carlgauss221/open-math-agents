import Erdos1052Z11NearSeventhSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_050_checked : blockCheck 50 8 = true := by
  decide +kernel

theorem rows_058_checked : blockCheck 58 9 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows
