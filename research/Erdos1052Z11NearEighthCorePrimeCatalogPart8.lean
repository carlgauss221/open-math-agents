import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_23_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 54).take 7) = true := by
  decide +kernel

theorem near_eighth_core_chunk_24_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 61).take 8) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
