import Erdos1052Z11NearEighteenBinaryPrefixData

namespace OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion

open private nearNinePrimeTreePart5 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

theorem near_part_5_checked : prefixTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEighteenBinaryPrefixExclusion
