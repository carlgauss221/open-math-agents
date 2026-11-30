import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_23_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 22).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_24_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 23).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_25_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 24).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_26_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 25).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_27_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 26).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
