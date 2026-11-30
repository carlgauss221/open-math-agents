import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_5_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 4).take 1) = true := by
  decide +kernel

theorem near_eighth_core_chunk_6_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 5).take 2) = true := by
  decide +kernel

theorem near_eighth_core_chunk_7_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 7).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
