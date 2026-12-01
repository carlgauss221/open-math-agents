import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_036 :
    sharedCatalogCheck ((farNinePrimeList.drop 603).take 49) = true := by
  decide +kernel

theorem middle_shared_catalog_037 :
    sharedCatalogCheck ((farNinePrimeList.drop 652).take 54) = true := by
  decide +kernel

theorem middle_shared_catalog_038 :
    sharedCatalogCheck ((farNinePrimeList.drop 706).take 31) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
