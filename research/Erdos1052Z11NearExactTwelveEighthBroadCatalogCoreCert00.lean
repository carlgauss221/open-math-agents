import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wCoreSlice0 :
    ((sharedWCoreRows.drop 0).take 4).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

theorem wCoreSlice1 :
    ((sharedWCoreRows.drop 4).take 5).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

theorem wCoreSlice2 :
    ((sharedWCoreRows.drop 9).take 7).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
