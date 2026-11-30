import Erdos1052Z11FarEighthCoreChecksBase

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNineCoreMultiplierList)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem far_eighth_core_chunk_06_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 11).take 3) = true := by
  decide +kernel

theorem far_eighth_core_chunk_07_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 14).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarEighthPrimeCatalog
