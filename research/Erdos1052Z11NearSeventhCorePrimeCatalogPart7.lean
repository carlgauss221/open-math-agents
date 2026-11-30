import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_18_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 54).take 10) = true := by
  decide +kernel

theorem near_seventh_core_chunk_19_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 64).take 13) = true := by
  decide +kernel

theorem near_seventh_core_chunk_20_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 77).take 20) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
