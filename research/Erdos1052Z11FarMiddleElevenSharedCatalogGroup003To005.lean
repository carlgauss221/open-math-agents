import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_003 :
    sharedCatalogCheck ((farNinePrimeList.drop 11).take 4) = true := by
  decide +kernel

theorem middle_shared_catalog_004 :
    sharedCatalogCheck ((farNinePrimeList.drop 15).take 5) = true := by
  decide +kernel

theorem middle_shared_catalog_005 :
    sharedCatalogCheck ((farNinePrimeList.drop 20).take 5) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
