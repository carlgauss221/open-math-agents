import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_0043 :
    nearOneSeedRangeCheck 43 25 = true := by
  decide +kernel

private theorem checked_from_0068 :
    nearOneSeedRangeCheck 68 28 = true := by
  decide +kernel

theorem near_one_seed_checked_part_2 :
    nearOneSeedRangeCheck 43 53 = true :=
  near_one_seed_range_check_append
    (checked_from_0043)
    (checked_from_0068)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
