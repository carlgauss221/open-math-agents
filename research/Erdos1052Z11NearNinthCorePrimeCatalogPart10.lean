import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_37_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 39).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_38_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 41).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_39_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 42).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_40_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 43).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_41_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 44).take 1) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
