import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_3896 :
    nearOneSeedRangeCheck 3896 128 = true := by
  decide +kernel

private theorem checked_from_4024 :
    nearOneSeedRangeCheck 4024 167 = true := by
  decide +kernel

theorem near_one_seed_checked_part_17_second :
    nearOneSeedRangeCheck 3896 295 = true :=
  near_one_seed_range_check_append checked_from_3896 checked_from_4024

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
