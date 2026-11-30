import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wCoreSlice6 :
    ((sharedWCoreRows.drop 53).take 24).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

theorem wCoreSlice7 :
    ((sharedWCoreRows.drop 77).take 50).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

theorem wCoreSlice8 :
    ((sharedWCoreRows.drop 127).take 77).all (wSharedRowCheck 103 30) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
