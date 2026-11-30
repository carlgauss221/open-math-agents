import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedData

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem wOmittedChunk36_checked : wOmittedChunk36.checked = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
