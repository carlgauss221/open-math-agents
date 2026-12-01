import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_024 :
    sharedCatalogCheck ((farNinePrimeList.drop 95).take 9) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_025 :
    sharedCatalogCheck ((farNinePrimeList.drop 104).take 8) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_026 :
    sharedCatalogCheck ((farNinePrimeList.drop 112).take 10) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_027 :
    sharedCatalogCheck ((farNinePrimeList.drop 122).take 11) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
