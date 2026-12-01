import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_2487 :
    nearOneSeedRangeCheck 2487 167 = true := by
  decide +kernel

private theorem checked_from_2654 :
    nearOneSeedRangeCheck 2654 181 = true := by
  decide +kernel

theorem near_one_seed_checked_part_14 :
    nearOneSeedRangeCheck 2487 348 = true :=
  near_one_seed_range_check_append
    (checked_from_2487)
    (checked_from_2654)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
