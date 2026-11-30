import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wPriorSlice6 :
    ((sharedWPriorRows.drop 127).take 33).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice7 :
    ((sharedWPriorRows.drop 160).take 38).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice8 :
    ((sharedWPriorRows.drop 198).take 45).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
