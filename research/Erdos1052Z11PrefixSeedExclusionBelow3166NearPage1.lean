import Erdos1052Z11PrefixSeedExclusionBelow3166Checks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrefixSeedExclusionBelow3166

open private nearNinePrimeTreePart3 nearNinePrimeTreePart4 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3500

theorem near_part_3_checked : prefixTreeSeedCheckBelow3166 nearNinePrimeTreePart3 = true :=
  by decide +kernel

theorem near_part_4_checked : prefixTreeSeedCheckBelow3166 nearNinePrimeTreePart4 = true :=
  by decide +kernel

end OMA.Erdos1052Z11PrefixSeedExclusionBelow3166
