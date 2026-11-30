import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_17_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 30).take 4) = true := by
  decide +kernel

theorem near_eighth_core_chunk_18_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 34).take 4) = true := by
  decide +kernel

theorem near_eighth_core_chunk_19_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 38).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
