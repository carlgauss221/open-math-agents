import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_0096 :
    nearOneSeedRangeCheck 96 32 = true := by
  decide +kernel

private theorem checked_from_0128 :
    nearOneSeedRangeCheck 128 35 = true := by
  decide +kernel

theorem near_one_seed_checked_part_3 :
    nearOneSeedRangeCheck 96 67 = true :=
  near_one_seed_range_check_append
    (checked_from_0096)
    (checked_from_0128)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
