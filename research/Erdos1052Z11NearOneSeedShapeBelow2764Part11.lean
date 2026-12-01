import Erdos1052Z11NearOneSeedShapeBelow2764Base

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2764

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

theorem near_one_seed_range_1_481_checked :
    nearOneSeedPartRangeCheck 1 481 125 = true := by
  decide +kernel

theorem near_one_seed_range_1_606_checked :
    nearOneSeedPartRangeCheck 1 606 125 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearOneSeedShapeBelow2764
