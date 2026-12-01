import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_028 :
    sharedCatalogCheck ((farNinePrimeList.drop 133).take 11) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_029 :
    sharedCatalogCheck ((farNinePrimeList.drop 144).take 12) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_030 :
    sharedCatalogCheck ((farNinePrimeList.drop 156).take 12) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_031 :
    sharedCatalogCheck ((farNinePrimeList.drop 168).take 13) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
