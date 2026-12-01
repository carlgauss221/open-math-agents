import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_4191 :
    nearOneSeedRangeCheck 4191 365 = true := by
  decide +kernel

private theorem checked_from_4556 :
    nearOneSeedRangeCheck 4556 717 = true := by
  decide +kernel

theorem near_one_seed_checked_part_18_first : nearOneSeedRangeCheck 4191 1082 = true :=
  near_one_seed_range_check_append checked_from_4191 (checked_from_4556)

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
