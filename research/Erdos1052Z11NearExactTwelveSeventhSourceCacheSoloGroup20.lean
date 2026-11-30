import Erdos1052Z11NearExactTwelveSeventhSourceCacheCheckSupport

namespace OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem seventh_source_cache_solo_group_20 : seventhSourceCacheSoloGroupCheck 152 8 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache
