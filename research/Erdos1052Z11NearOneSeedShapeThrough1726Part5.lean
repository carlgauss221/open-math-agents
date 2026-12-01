import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_0255 :
    nearOneSeedRangeCheck 255 70 = true := by
  decide +kernel

private theorem checked_from_0325 :
    nearOneSeedRangeCheck 325 90 = true := by
  decide +kernel

theorem near_one_seed_checked_part_5 :
    nearOneSeedRangeCheck 255 160 = true :=
  near_one_seed_range_check_append
    (checked_from_0255)
    (checked_from_0325)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
