import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wMixedSlice0 :
    ((sharedWMixedRows.drop 0).take 230).all (wSharedRowCheck 9 3) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
