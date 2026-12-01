import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_000 :
    sharedCatalogCheck ((farNinePrimeList.drop 0).take 2) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_001 :
    sharedCatalogCheck ((farNinePrimeList.drop 2).take 2) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_002 :
    sharedCatalogCheck ((farNinePrimeList.drop 4).take 3) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_003 :
    sharedCatalogCheck ((farNinePrimeList.drop 7).take 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
