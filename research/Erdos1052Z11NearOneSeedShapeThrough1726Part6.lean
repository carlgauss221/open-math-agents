import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_0415 :
    nearOneSeedRangeCheck 415 90 = true := by
  decide +kernel

private theorem checked_from_0505 :
    nearOneSeedRangeCheck 505 107 = true := by
  decide +kernel

theorem near_one_seed_checked_part_6 :
    nearOneSeedRangeCheck 415 197 = true :=
  near_one_seed_range_check_append
    (checked_from_0415)
    (checked_from_0505)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
