import Erdos1052Z11PrefixSeedExclusionAt2894Checks

namespace OMA.Erdos1052Z11PrefixSeedExclusionAt2894

open private nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 18000

theorem near_part_7_checked : prefixTreeSeedCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

theorem near_part_8_checked : prefixTreeSeedCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

end OMA.Erdos1052Z11PrefixSeedExclusionAt2894
