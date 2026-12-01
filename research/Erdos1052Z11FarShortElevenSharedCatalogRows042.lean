import Erdos1052Z11FarShortElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem shared_catalog_042 :
    sharedCatalogCheck ((farNinePrimeList.drop 499).take 37) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenPrimeNested
