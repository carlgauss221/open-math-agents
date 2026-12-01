import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_012 :
    sharedCatalogCheck ((farNinePrimeList.drop 31).take 3) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_013 :
    sharedCatalogCheck ((farNinePrimeList.drop 34).take 4) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_014 :
    sharedCatalogCheck ((farNinePrimeList.drop 38).take 4) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_015 :
    sharedCatalogCheck ((farNinePrimeList.drop 42).take 4) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
