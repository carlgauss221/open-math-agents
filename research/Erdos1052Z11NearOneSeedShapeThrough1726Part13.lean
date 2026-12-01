import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_2165 :
    nearOneSeedRangeCheck 2165 161 = true := by
  decide +kernel

private theorem checked_from_2326 :
    nearOneSeedRangeCheck 2326 161 = true := by
  decide +kernel

theorem near_one_seed_checked_part_13 :
    nearOneSeedRangeCheck 2165 322 = true :=
  near_one_seed_range_check_append
    (checked_from_2165)
    (checked_from_2326)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
