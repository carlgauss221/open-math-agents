import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_11_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 12).take 2) = true := by
  decide +kernel

theorem near_eighth_core_chunk_12_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 14).take 3) = true := by
  decide +kernel

theorem near_eighth_core_chunk_13_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 17).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
