import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_044 :
    sharedCatalogCheck ((farNinePrimeList.drop 402).take 26) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_045 :
    sharedCatalogCheck ((farNinePrimeList.drop 428).take 27) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_046 :
    sharedCatalogCheck ((farNinePrimeList.drop 455).take 29) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_047 :
    sharedCatalogCheck ((farNinePrimeList.drop 484).take 30) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
