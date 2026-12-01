import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_1854 :
    nearOneSeedRangeCheck 1854 150 = true := by
  decide +kernel

private theorem checked_from_2004 :
    nearOneSeedRangeCheck 2004 161 = true := by
  decide +kernel

theorem near_one_seed_checked_part_12 :
    nearOneSeedRangeCheck 1854 311 = true :=
  near_one_seed_range_check_append
    (checked_from_1854)
    (checked_from_2004)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
