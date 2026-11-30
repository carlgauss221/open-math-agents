import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedRows

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wPriorSlice3 :
    ((sharedWPriorRows.drop 50).take 22).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice4 :
    ((sharedWPriorRows.drop 72).take 26).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

theorem wPriorSlice5 :
    ((sharedWPriorRows.drop 98).take 29).all (wSharedRowCheck 38 11) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
