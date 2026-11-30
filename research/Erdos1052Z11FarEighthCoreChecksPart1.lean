import Erdos1052Z11FarEighthCoreChecksBase

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNineCoreMultiplierList)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem far_eighth_core_chunk_00_checked :
    farEighthCoreRowsCheck (farNineCoreMultiplierList.take 1) = true := by
  decide +kernel

theorem far_eighth_core_chunk_01_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 1).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarEighthPrimeCatalog
