import Erdos1052Z11PrefixSeedExclusionAt2894Checks

namespace OMA.Erdos1052Z11PrefixSeedExclusionAt2894

open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 18000

theorem near_part_1_checked : prefixTreeSeedCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

theorem near_part_2_checked : prefixTreeSeedCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

end OMA.Erdos1052Z11PrefixSeedExclusionAt2894
