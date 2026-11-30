import Erdos1052Z11NearEighthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_eighth_core_chunk_28_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 114).take 4) = true := by
  decide +kernel

theorem near_eighth_core_chunk_29_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 118).take 20) = true := by
  decide +kernel

theorem near_eighth_core_chunk_30_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 138).take 20) = true := by
  decide +kernel

theorem near_eighth_core_chunk_31_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 158).take 9) = true := by
  decide +kernel

theorem near_eighth_core_chunk_32_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 167).take 20) = true := by
  decide +kernel

theorem near_eighth_core_chunk_33_check :
    nearEighthCoreRowsCheck ((eighthCoreMultipliers.drop 187).take 20) = true := by
  decide +kernel

theorem near_eighth_core_chunk_34_check :
    nearEighthCoreRowsCheck (eighthCoreMultipliers.drop 207) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
