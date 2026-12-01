import Erdos1052Z11PrefixSeedExclusionAt2894Checks

namespace OMA.Erdos1052Z11PrefixSeedExclusionAt2894

open private nearNinePrimeTreePart5 nearNinePrimeTreePart6 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 18000

theorem near_part_5_checked : prefixTreeSeedCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

theorem near_part_6_checked : prefixTreeSeedCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

end OMA.Erdos1052Z11PrefixSeedExclusionAt2894
