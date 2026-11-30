import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_7_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 9).take 2) = true := by
  decide +kernel

theorem near_seventh_core_chunk_8_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 11).take 2) = true := by
  decide +kernel

theorem near_seventh_core_chunk_9_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 13).take 4) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
