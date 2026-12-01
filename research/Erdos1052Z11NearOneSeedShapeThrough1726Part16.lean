import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_3200 :
    nearOneSeedRangeCheck 3200 214 = true := by
  decide +kernel

private theorem checked_from_3414 :
    nearOneSeedRangeCheck 3414 241 = true := by
  decide +kernel

theorem near_one_seed_checked_part_16 :
    nearOneSeedRangeCheck 3200 455 = true :=
  near_one_seed_range_check_append
    (checked_from_3200)
    (checked_from_3414)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
