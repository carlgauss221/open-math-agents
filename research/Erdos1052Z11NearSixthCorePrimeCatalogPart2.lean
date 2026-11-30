import Erdos1052Z11NearSixthCorePrimeCatalogBase

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData (sixthCoreMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

theorem near_sixth_core_chunk_4_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 5).take 2) = true := by
  decide +kernel

theorem near_sixth_core_chunk_5_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 7).take 2) = true := by
  decide +kernel

theorem near_sixth_core_chunk_6_check :
    nearSixthCoreRowsCheck ((sixthCoreMultiplierList.drop 9).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
