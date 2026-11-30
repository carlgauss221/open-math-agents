import Erdos1052Z11NearSeventhCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_seventh_core_chunk_21_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 97).take 8) = true := by
  decide +kernel

theorem near_seventh_core_chunk_22_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 105).take 20) = true := by
  decide +kernel

theorem near_seventh_core_chunk_23_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 125).take 20) = true := by
  decide +kernel

theorem near_seventh_core_chunk_24_check :
    nearSeventhCoreRowsCheck ((seventhCoreMultipliers.drop 145).take 20) = true := by
  decide +kernel

theorem near_seventh_core_chunk_25_check :
    nearSeventhCoreRowsCheck (seventhCoreMultipliers.drop 165) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
