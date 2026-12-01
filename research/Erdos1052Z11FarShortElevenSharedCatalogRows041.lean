import Erdos1052Z11FarShortElevenSharedCatalogKernel

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem shared_catalog_041 :
    sharedCatalogCheck ((farNinePrimeList.drop 464).take 35) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarShortElevenPrimeNested
