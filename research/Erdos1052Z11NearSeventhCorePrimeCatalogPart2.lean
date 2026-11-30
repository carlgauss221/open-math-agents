import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_4_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 4).take 2) = true := by
  decide +kernel

theorem near_seventh_core_chunk_5_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 6).take 2) = true := by
  decide +kernel

theorem near_seventh_core_chunk_6_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 8).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
