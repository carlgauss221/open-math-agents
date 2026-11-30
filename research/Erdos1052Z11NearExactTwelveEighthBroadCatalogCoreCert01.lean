import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wCoreSlice3 :
    ((sharedWCoreRows.drop 16).take 10).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

theorem wCoreSlice4 :
    ((sharedWCoreRows.drop 26).take 12).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

theorem wCoreSlice5 :
    ((sharedWCoreRows.drop 38).take 15).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
