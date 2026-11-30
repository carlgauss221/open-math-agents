import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_25_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 69).take 9) = true := by
  decide +kernel

theorem near_eighth_core_chunk_26_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 78).take 16) = true := by
  decide +kernel

theorem near_eighth_core_chunk_27_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 94).take 20) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
