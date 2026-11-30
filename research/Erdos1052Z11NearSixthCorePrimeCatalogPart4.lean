import Erdos1052Z11NearSixthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData (sixthCoreMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_sixth_core_chunk_10_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 24).take 5) = true := by
  decide +kernel

theorem near_sixth_core_chunk_11_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 29).take 6) = true := by
  decide +kernel

theorem near_sixth_core_chunk_12_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 35).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
