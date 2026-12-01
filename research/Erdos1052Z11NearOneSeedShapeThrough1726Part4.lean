import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_0163 :
    nearOneSeedRangeCheck 163 40 = true := by
  decide +kernel

private theorem checked_from_0203 :
    nearOneSeedRangeCheck 203 52 = true := by
  decide +kernel

theorem near_one_seed_checked_part_4 :
    nearOneSeedRangeCheck 163 92 = true :=
  near_one_seed_range_check_append
    (checked_from_0163)
    (checked_from_0203)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
