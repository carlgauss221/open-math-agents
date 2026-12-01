import Erdos1052Z11NearOneSeedShapeAt2894Base

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_at_2894_3_0 :
    nearOneSeedPartRangeCheckAt2894 3 0 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_3_128 :
    nearOneSeedPartRangeCheckAt2894 3 128 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_3_256 :
    nearOneSeedPartRangeCheckAt2894 3 256 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_3_384 :
    nearOneSeedPartRangeCheckAt2894 3 384 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_3_512 :
    nearOneSeedPartRangeCheckAt2894 3 512 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_3_640 :
    nearOneSeedPartRangeCheckAt2894 3 640 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2894_3_768 :
    nearOneSeedPartRangeCheckAt2894 3 768 126 = true := by
  decide +kernel

theorem near_one_seed_part_at_2894_3 :
    nearOneSeedParts[3]!.all nearOneSeedParentCheckAt2894 = true :=
  near_one_seed_part_checked_at_2894 (i := 3) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_at_2894 (part := 3) (start := 0) (n := 384) (m := 510)
      (near_one_seed_part_range_append_at_2894 (part := 3) (start := 0) (n := 128) (m := 256)
        near_one_seed_range_at_2894_3_0
        (near_one_seed_part_range_append_at_2894 (part := 3) (start := 128) (n := 128) (m := 128)
          near_one_seed_range_at_2894_3_128
          near_one_seed_range_at_2894_3_256))
      (near_one_seed_part_range_append_at_2894 (part := 3) (start := 384) (n := 256) (m := 254)
        (near_one_seed_part_range_append_at_2894 (part := 3) (start := 384) (n := 128) (m := 128)
          near_one_seed_range_at_2894_3_384
          near_one_seed_range_at_2894_3_512)
        (near_one_seed_part_range_append_at_2894 (part := 3) (start := 640) (n := 128) (m := 126)
          near_one_seed_range_at_2894_3_640
          near_one_seed_range_at_2894_3_768)))

end OMA.Erdos1052Z11SeedShapesAt2894
