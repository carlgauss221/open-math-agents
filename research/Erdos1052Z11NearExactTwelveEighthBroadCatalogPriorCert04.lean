import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wPriorSlice12 :
    ((sharedWPriorRows.drop 438).take 95).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice13 :
    ((sharedWPriorRows.drop 533).take 118).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice14 :
    ((sharedWPriorRows.drop 651).take 153).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
