import Erdos1052Z11FarEighthCoreChecksBase

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farNineCoreMultiplierList)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem far_eighth_core_chunk_14_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 64).take 20) = true := by
  decide +kernel

theorem far_eighth_core_chunk_15_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 84).take 20) = true := by
  decide +kernel

theorem far_eighth_core_chunk_16_checked :
    farEighthCoreRowsCheck ((farNineCoreMultiplierList.drop 104).take 20) = true := by
  decide +kernel

theorem far_eighth_core_chunk_17_checked :
    farEighthCoreRowsCheck (farNineCoreMultiplierList.drop 124) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarEighthPrimeCatalog
