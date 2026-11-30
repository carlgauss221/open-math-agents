import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wPriorSlice9 :
    ((sharedWPriorRows.drop 243).take 53).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice10 :
    ((sharedWPriorRows.drop 296).take 64).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice11 :
    ((sharedWPriorRows.drop 360).take 78).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
