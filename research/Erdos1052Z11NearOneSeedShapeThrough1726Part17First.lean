import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_3655 :
    nearOneSeedRangeCheck 3655 121 = true := by
  decide +kernel

private theorem checked_from_3776 :
    nearOneSeedRangeCheck 3776 120 = true := by
  decide +kernel

theorem near_one_seed_checked_part_17_first :
    nearOneSeedRangeCheck 3655 241 = true :=
  near_one_seed_range_check_append checked_from_3655 checked_from_3776

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
