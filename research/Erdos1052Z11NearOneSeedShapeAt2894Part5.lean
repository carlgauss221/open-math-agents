import Erdos1052Z11NearOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_at_2894_4_0 :
    nearOneSeedPartRangeCheckAt2894 4 0 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_4_192 :
    nearOneSeedPartRangeCheckAt2894 4 192 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_4_384 :
    nearOneSeedPartRangeCheckAt2894 4 384 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_4_576 :
    nearOneSeedPartRangeCheckAt2894 4 576 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_4_768 :
    nearOneSeedPartRangeCheckAt2894 4 768 125 = true := by
  decide +kernel

theorem near_one_seed_part_at_2894_4 :
    nearOneSeedParts[4]!.all nearOneSeedParentCheckAt2894 = true :=
  near_one_seed_part_checked_at_2894 (i := 4) (n := 893) (by decide +kernel)
    (near_one_seed_part_range_append_at_2894 (part := 4) (start := 0) (n := 384) (m := 509)
      (near_one_seed_part_range_append_at_2894 (part := 4) (start := 0) (n := 192) (m := 192)
        near_one_seed_range_at_2894_4_0
        near_one_seed_range_at_2894_4_192)
      (near_one_seed_part_range_append_at_2894 (part := 4) (start := 384) (n := 192) (m := 317)
        near_one_seed_range_at_2894_4_384
        (near_one_seed_part_range_append_at_2894 (part := 4) (start := 576) (n := 192) (m := 125)
          near_one_seed_range_at_2894_4_576
          near_one_seed_range_at_2894_4_768)))

end OMA.Erdos1052Z11SeedShapesAt2894
