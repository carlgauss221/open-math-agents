import Erdos1052Z11NearOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_at_2894_5_0 :
    nearOneSeedPartRangeCheckAt2894 5 0 447 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_5_447 :
    nearOneSeedPartRangeCheckAt2894 5 447 447 = true := by
  decide +kernel

theorem near_one_seed_part_at_2894_5 :
    nearOneSeedParts[5]!.all nearOneSeedParentCheckAt2894 = true :=
  near_one_seed_part_checked_at_2894 (i := 5) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_at_2894 (part := 5) (start := 0) (n := 447) (m := 447)
      near_one_seed_range_at_2894_5_0
      near_one_seed_range_at_2894_5_447)

end OMA.Erdos1052Z11SeedShapesAt2894
