import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_13_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 29).take 5) = true := by
  decide +kernel

theorem near_seventh_core_chunk_14_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 34).take 4) = true := by
  decide +kernel

theorem near_seventh_core_chunk_15_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 38).take 4) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
