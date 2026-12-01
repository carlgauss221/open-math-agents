import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_2835 :
    nearOneSeedRangeCheck 2835 181 = true := by
  decide +kernel

private theorem checked_from_3016 :
    nearOneSeedRangeCheck 3016 184 = true := by
  decide +kernel

theorem near_one_seed_checked_part_15 :
    nearOneSeedRangeCheck 2835 365 = true :=
  near_one_seed_range_check_append
    (checked_from_2835)
    (checked_from_3016)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
