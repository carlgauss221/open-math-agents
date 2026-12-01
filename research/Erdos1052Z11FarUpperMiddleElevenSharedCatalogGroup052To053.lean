import Erdos1052Z11FarUpperMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem upper_middle_shared_catalog_052 :
    sharedCatalogCheck ((farNinePrimeList.drop 659).take 43) = true := by
  decide +kernel

theorem upper_middle_shared_catalog_053 :
    sharedCatalogCheck ((farNinePrimeList.drop 702).take 35) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
