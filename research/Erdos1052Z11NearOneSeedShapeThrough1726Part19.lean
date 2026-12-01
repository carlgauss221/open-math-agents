import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_6723 :
    nearOneSeedRangeCheck 6723 427 = true := by
  decide +kernel

theorem near_one_seed_checked_part_19 :
    nearOneSeedRangeCheck 6723 427 = true :=
  checked_from_6723

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
