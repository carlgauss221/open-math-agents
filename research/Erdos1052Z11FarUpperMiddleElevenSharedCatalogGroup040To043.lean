import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_040 :
    sharedCatalogCheck ((farNinePrimeList.drop 311).take 21) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_041 :
    sharedCatalogCheck ((farNinePrimeList.drop 332).take 22) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_042 :
    sharedCatalogCheck ((farNinePrimeList.drop 354).take 23) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_043 :
    sharedCatalogCheck ((farNinePrimeList.drop 377).take 25) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
