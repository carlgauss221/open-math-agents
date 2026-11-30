import Erdos1052Z11NearSixthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData (sixthCoreMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_sixth_core_chunk_7_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 11).take 3) = true := by
  decide +kernel

theorem near_sixth_core_chunk_8_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 14).take 5) = true := by
  decide +kernel

theorem near_sixth_core_chunk_9_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 19).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
