import Erdos1052Z11NearNinthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_ninth_core_chunk_80_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 171).take 7) = true := by
  decide +kernel

theorem near_ninth_core_chunk_81_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 178).take 9) = true := by
  decide +kernel

theorem near_ninth_core_chunk_82_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 187).take 11) = true := by
  decide +kernel

theorem near_ninth_core_chunk_83_check :
    nearNinthCoreRowsCheck ((ninthCoreMultipliers.drop 198).take 9) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
