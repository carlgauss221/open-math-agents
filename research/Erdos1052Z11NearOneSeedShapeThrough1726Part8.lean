import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_0834 :
    nearOneSeedRangeCheck 834 111 = true := by
  decide +kernel

private theorem checked_from_0945 :
    nearOneSeedRangeCheck 945 123 = true := by
  decide +kernel

theorem near_one_seed_checked_part_8 :
    nearOneSeedRangeCheck 834 234 = true :=
  near_one_seed_range_check_append
    (checked_from_0834)
    (checked_from_0945)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
