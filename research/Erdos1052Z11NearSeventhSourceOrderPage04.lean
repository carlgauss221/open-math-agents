import Erdos1052Z11NearSeventhSourceOrderCheck
import Erdos1052Z11NearSixCatalogData

namespace OMA.Erdos1052Z11NearSeventhSourceOrder

open OMA.Erdos1052Z11NearSixCatalogData (nearSixPrimeList)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 6500

theorem source_list_checked_192 : seventhSourceListCheck ((nearSixPrimeList.drop 192).take 64) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSeventhSourceOrder
