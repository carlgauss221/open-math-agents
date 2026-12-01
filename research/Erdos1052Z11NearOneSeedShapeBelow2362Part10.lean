import Erdos1052Z11NearOneSeedShapeBelow2362Base

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2362

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 12000

theorem near_one_seed_range_1_231_checked :
    nearOneSeedPartRangeCheck 1 231 125 = true := by
  decide +kernel

theorem near_one_seed_range_1_356_checked :
    nearOneSeedPartRangeCheck 1 356 125 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearOneSeedShapeBelow2362
