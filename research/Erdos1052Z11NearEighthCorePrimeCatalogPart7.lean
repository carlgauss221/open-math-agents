import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_20_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 41).take 3) = true := by
  decide +kernel

theorem near_eighth_core_chunk_21_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 44).take 5) = true := by
  decide +kernel

theorem near_eighth_core_chunk_22_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 49).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
