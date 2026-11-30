import Erdos1052Z11FarNinthSourcePrimeCatalogRows

namespace OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem rows_028_checked : blockCheck 28 8 = true := by
  decide +kernel

theorem rows_036_checked : blockCheck 36 9 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarNinthSourcePrimeCatalogRows
