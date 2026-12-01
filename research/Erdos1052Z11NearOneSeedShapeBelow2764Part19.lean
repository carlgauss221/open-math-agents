import Erdos1052Z11NearOneSeedShapeBelow2764Base

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2764

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

theorem near_one_seed_range_4_230_checked :
    nearOneSeedPartRangeCheck 4 230 240 = true := by
  decide +kernel

theorem near_one_seed_range_4_470_checked :
    nearOneSeedPartRangeCheck 4 470 423 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearOneSeedShapeBelow2764
