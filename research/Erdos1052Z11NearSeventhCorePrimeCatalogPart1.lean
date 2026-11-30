import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_1_check :
    nearSeventhCoreRowsCheck (seventhCoreMultipliers.take 1) = true := by
  decide +kernel

theorem near_seventh_core_chunk_2_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 1).take 2) = true := by
  decide +kernel

theorem near_seventh_core_chunk_3_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 3).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
