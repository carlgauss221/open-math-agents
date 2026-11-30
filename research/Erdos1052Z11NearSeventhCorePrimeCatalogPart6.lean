import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_16_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 42).take 5) = true := by
  decide +kernel

theorem near_seventh_core_chunk_17_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 47).take 7) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
