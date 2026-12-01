import Erdos1052Z11NearOneSeedShapeBelow2764Base

namespace OMA.Erdos1052Z11NearOneSeedShapeBelow2764

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

theorem near_one_seed_range_2_587_checked :
    nearOneSeedPartRangeCheck 2 587 153 = true := by
  decide +kernel

theorem near_one_seed_range_2_740_checked :
    nearOneSeedPartRangeCheck 2 740 154 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearOneSeedShapeBelow2764
