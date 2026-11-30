import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_17_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 16).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_18_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 17).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_19_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 18).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_20_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 19).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_21_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 20).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_22_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 21).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
