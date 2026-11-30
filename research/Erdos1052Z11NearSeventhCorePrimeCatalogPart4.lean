import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_10_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 17).take 4) = true := by
  decide +kernel

theorem near_seventh_core_chunk_11_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 21).take 4) = true := by
  decide +kernel

theorem near_seventh_core_chunk_12_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 25).take 4) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
