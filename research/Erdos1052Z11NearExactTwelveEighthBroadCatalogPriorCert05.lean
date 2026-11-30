import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wPriorSlice15 :
    ((sharedWPriorRows.drop 804).take 132).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
