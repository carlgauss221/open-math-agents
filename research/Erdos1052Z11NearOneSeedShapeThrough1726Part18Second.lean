import Erdos1052Z11NearOneSeedShapeThrough1726Base

namespace OMA.Erdos1052Z11NearOneSeedShapeThrough1726

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 10000

private theorem checked_from_5273 :
    nearOneSeedRangeCheck 5273 500 = true := by
  decide +kernel

private theorem checked_from_5773 :
    nearOneSeedRangeCheck 5773 500 = true := by
  decide +kernel

private theorem checked_from_6273 :
    nearOneSeedRangeCheck 6273 450 = true := by
  decide +kernel

theorem near_one_seed_checked_part_18_second : nearOneSeedRangeCheck 5273 1450 = true :=
  near_one_seed_range_check_append checked_from_5273 (near_one_seed_range_check_append checked_from_5773 (checked_from_6273))

end OMA.Erdos1052Z11NearOneSeedShapeThrough1726
