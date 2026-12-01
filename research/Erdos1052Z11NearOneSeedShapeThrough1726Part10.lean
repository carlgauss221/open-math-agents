import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_1330 :
    nearOneSeedRangeCheck 1330 131 = true := by
  decide +kernel

private theorem checked_from_1461 :
    nearOneSeedRangeCheck 1461 131 = true := by
  decide +kernel

theorem near_one_seed_checked_part_10 :
    nearOneSeedRangeCheck 1330 262 = true :=
  near_one_seed_range_check_append
    (checked_from_1330)
    (checked_from_1461)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
