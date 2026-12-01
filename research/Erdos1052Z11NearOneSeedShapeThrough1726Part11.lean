import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_1592 :
    nearOneSeedRangeCheck 1592 131 = true := by
  decide +kernel

private theorem checked_from_1723 :
    nearOneSeedRangeCheck 1723 131 = true := by
  decide +kernel

theorem near_one_seed_checked_part_11 :
    nearOneSeedRangeCheck 1592 262 = true :=
  near_one_seed_range_check_append
    (checked_from_1592)
    (checked_from_1723)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
