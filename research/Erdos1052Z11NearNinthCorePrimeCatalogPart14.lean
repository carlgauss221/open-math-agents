import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_55_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 67).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_56_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 69).take 1) = true := by
  decide +kernel

theorem near_ninth_core_chunk_57_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 70).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_58_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 72).take 2) = true := by
  decide +kernel

theorem near_ninth_core_chunk_59_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 74).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
