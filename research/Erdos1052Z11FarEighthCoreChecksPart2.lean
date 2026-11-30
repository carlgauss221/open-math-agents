import Erdos1052Z11FarEighthCoreChecksBase

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNineCoreMultiplierList)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem far_eighth_core_chunk_02_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 3).take 2) = true := by
  decide +kernel

theorem far_eighth_core_chunk_03_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 5).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarEighthPrimeCatalog
