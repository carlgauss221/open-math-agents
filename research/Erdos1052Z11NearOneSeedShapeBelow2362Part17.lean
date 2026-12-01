import Erdos1052Z11NearOneSeedShapeBelow2362Base

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2362

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 12000

theorem near_one_seed_range_3_344_checked :
    nearOneSeedPartRangeCheck 3 344 175 = true := by
  decide +kernel

theorem near_one_seed_range_3_519_checked :
    nearOneSeedPartRangeCheck 3 519 203 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearOneSeedShapeBelow2362
