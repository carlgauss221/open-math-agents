import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_0000 :
    nearOneSeedRangeCheck 0 20 = true := by
  decide +kernel

private theorem checked_from_0020 :
    nearOneSeedRangeCheck 20 23 = true := by
  decide +kernel

theorem near_one_seed_checked_part_1 :
    nearOneSeedRangeCheck 0 43 = true :=
  near_one_seed_range_check_append
    (checked_from_0000)
    (checked_from_0020)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
