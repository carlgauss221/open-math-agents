import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_8_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 8).take 1) = true := by
  decide +kernel

theorem near_eighth_core_chunk_9_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 9).take 1) = true := by
  decide +kernel

theorem near_eighth_core_chunk_10_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 10).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
