import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_1_check :
    nearEighthCoreRowsCheck (eighthCoreMultipliers.take 1) = true := by
  decide +kernel

theorem near_eighth_core_chunk_2_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 1).take 1) = true := by
  decide +kernel

theorem near_eighth_core_chunk_3_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 2).take 1) = true := by
  decide +kernel

theorem near_eighth_core_chunk_4_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 3).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
