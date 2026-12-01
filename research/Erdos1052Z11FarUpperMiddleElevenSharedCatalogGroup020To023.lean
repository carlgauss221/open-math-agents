import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_020 :
    sharedCatalogCheck ((farNinePrimeList.drop 67).take 7) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_021 :
    sharedCatalogCheck ((farNinePrimeList.drop 74).take 6) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_022 :
    sharedCatalogCheck ((farNinePrimeList.drop 80).take 7) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_023 :
    sharedCatalogCheck ((farNinePrimeList.drop 87).take 8) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
