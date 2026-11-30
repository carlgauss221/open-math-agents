import Erdos1052Z11NearNineResidueBucketData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineResidueBuckets

open private nearNinePrimeTreePart3 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

theorem near_nine_covered_part_3 :
    nearNineBucketCoverCheck nearNinePrimeTreePart3.toList = true := by
  decide +kernel

end OMA.Erdos1052Z11NearNineResidueBuckets
