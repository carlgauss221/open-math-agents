import Erdos1052Z11NearOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_at_2894_1_0 :
    nearOneSeedPartRangeCheckAt2894 1 0 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_1_128 :
    nearOneSeedPartRangeCheckAt2894 1 128 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_1_256 :
    nearOneSeedPartRangeCheckAt2894 1 256 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_1_384 :
    nearOneSeedPartRangeCheckAt2894 1 384 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_1_512 :
    nearOneSeedPartRangeCheckAt2894 1 512 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_1_640 :
    nearOneSeedPartRangeCheckAt2894 1 640 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_1_768 :
    nearOneSeedPartRangeCheckAt2894 1 768 126 = true := by
  decide +kernel

theorem near_one_seed_part_at_2894_1 :
    nearOneSeedParts[1]!.all nearOneSeedParentCheckAt2894 = true :=
  near_one_seed_part_checked_at_2894 (i := 1) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_at_2894 (part := 1) (start := 0) (n := 384) (m := 510)
      (near_one_seed_part_range_append_at_2894 (part := 1) (start := 0) (n := 128) (m := 256)
        near_one_seed_range_at_2894_1_0
        (near_one_seed_part_range_append_at_2894 (part := 1) (start := 128) (n := 128) (m := 128)
          near_one_seed_range_at_2894_1_128
          near_one_seed_range_at_2894_1_256))
      (near_one_seed_part_range_append_at_2894 (part := 1) (start := 384) (n := 256) (m := 254)
        (near_one_seed_part_range_append_at_2894 (part := 1) (start := 384) (n := 128) (m := 128)
          near_one_seed_range_at_2894_1_384
          near_one_seed_range_at_2894_1_512)
        (near_one_seed_part_range_append_at_2894 (part := 1) (start := 640) (n := 128) (m := 126)
          near_one_seed_range_at_2894_1_640
          near_one_seed_range_at_2894_1_768)))

end OMA.Erdos1052Z11SeedShapesAt2894
