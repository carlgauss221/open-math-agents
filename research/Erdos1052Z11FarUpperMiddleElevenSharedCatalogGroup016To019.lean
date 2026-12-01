import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_016 :
    sharedCatalogCheck ((farNinePrimeList.drop 46).take 5) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_017 :
    sharedCatalogCheck ((farNinePrimeList.drop 51).take 4) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_018 :
    sharedCatalogCheck ((farNinePrimeList.drop 55).take 6) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_019 :
    sharedCatalogCheck ((farNinePrimeList.drop 61).take 6) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
