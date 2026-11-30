import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_12_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 11).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_13_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 12).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_14_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 13).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_15_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 14).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_16_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 15).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
