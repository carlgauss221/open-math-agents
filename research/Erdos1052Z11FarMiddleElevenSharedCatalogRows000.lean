import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_000 :
    sharedCatalogCheck ((farNinePrimeList.drop 0).take 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
