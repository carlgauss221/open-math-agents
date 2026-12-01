import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_004 :
    sharedCatalogCheck ((farNinePrimeList.drop 9).take 2) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_005 :
    sharedCatalogCheck ((farNinePrimeList.drop 11).take 3) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_006 :
    sharedCatalogCheck ((farNinePrimeList.drop 14).take 2) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_007 :
    sharedCatalogCheck ((farNinePrimeList.drop 16).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
