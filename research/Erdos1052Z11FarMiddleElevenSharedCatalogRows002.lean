import Erdos1052Z11FarMiddleElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem middle_shared_catalog_002 :
    sharedCatalogCheck ((farNinePrimeList.drop 7).take 4) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
