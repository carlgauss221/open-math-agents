import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_32_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 33).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_33_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 35).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_34_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 36).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_35_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 37).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_36_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 38).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
