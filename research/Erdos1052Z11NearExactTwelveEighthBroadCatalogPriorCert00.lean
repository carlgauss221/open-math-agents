import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wPriorSlice0 :
    ((sharedWPriorRows.drop 0).take 14).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice1 :
    ((sharedWPriorRows.drop 14).take 17).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice2 :
    ((sharedWPriorRows.drop 31).take 19).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
