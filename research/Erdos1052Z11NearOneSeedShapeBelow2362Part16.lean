import Erdos1052Z11NearOneSeedShapeBelow2362Base

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2362

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 12000

theorem near_one_seed_range_3_000_checked :
    nearOneSeedPartRangeCheck 3 0 172 = true := by
  decide +kernel

theorem near_one_seed_range_3_172_checked :
    nearOneSeedPartRangeCheck 3 172 172 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearOneSeedShapeBelow2362
