import Erdos1052Z11FarNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_345_checked : blockCheck 345 158 = true := by
  decide +kernel

theorem rows_503_checked : blockCheck 503 7 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows
