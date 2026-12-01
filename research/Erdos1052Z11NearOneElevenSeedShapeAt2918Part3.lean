import Erdos1052Z11NearOneElevenSeedShapeAt2918Base

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_at_2918_3_0 :
    nearOneSeedPartRangeCheckAt2918 3 0 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_3_128 :
    nearOneSeedPartRangeCheckAt2918 3 128 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_3_256 :
    nearOneSeedPartRangeCheckAt2918 3 256 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_3_384 :
    nearOneSeedPartRangeCheckAt2918 3 384 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_3_512 :
    nearOneSeedPartRangeCheckAt2918 3 512 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_3_640 :
    nearOneSeedPartRangeCheckAt2918 3 640 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_3_768 :
    nearOneSeedPartRangeCheckAt2918 3 768 126 = true := by
  decide +kernel

theorem near_one_seed_part_at_2918_3 :
    nearOneSeedParts[3]!.all nearOneSeedParentCheckAt2918 = true :=
  near_one_seed_part_checked_at_2918 (i := 3) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_at_2918 (part := 3) (start := 0) (n := 384) (m := 510)
      (near_one_seed_part_range_append_at_2918 (part := 3) (start := 0) (n := 128) (m := 256)
        near_one_seed_range_at_2918_3_0
        (near_one_seed_part_range_append_at_2918 (part := 3) (start := 128) (n := 128) (m := 128)
          near_one_seed_range_at_2918_3_128
          near_one_seed_range_at_2918_3_256))
      (near_one_seed_part_range_append_at_2918 (part := 3) (start := 384) (n := 256) (m := 254)
        (near_one_seed_part_range_append_at_2918 (part := 3) (start := 384) (n := 128) (m := 128)
          near_one_seed_range_at_2918_3_384
          near_one_seed_range_at_2918_3_512)
        (near_one_seed_part_range_append_at_2918 (part := 3) (start := 640) (n := 128) (m := 126)
          near_one_seed_range_at_2918_3_640
          near_one_seed_range_at_2918_3_768)))

private theorem near_one_seed_range_at_2918_4_0 :
    nearOneSeedPartRangeCheckAt2918 4 0 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_4_192 :
    nearOneSeedPartRangeCheckAt2918 4 192 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_4_384 :
    nearOneSeedPartRangeCheckAt2918 4 384 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_4_576 :
    nearOneSeedPartRangeCheckAt2918 4 576 192 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_4_768 :
    nearOneSeedPartRangeCheckAt2918 4 768 125 = true := by
  decide +kernel

theorem near_one_seed_part_at_2918_4 :
    nearOneSeedParts[4]!.all nearOneSeedParentCheckAt2918 = true :=
  near_one_seed_part_checked_at_2918 (i := 4) (n := 893) (by decide +kernel)
    (near_one_seed_part_range_append_at_2918 (part := 4) (start := 0) (n := 384) (m := 509)
      (near_one_seed_part_range_append_at_2918 (part := 4) (start := 0) (n := 192) (m := 192)
        near_one_seed_range_at_2918_4_0
        near_one_seed_range_at_2918_4_192)
      (near_one_seed_part_range_append_at_2918 (part := 4) (start := 384) (n := 192) (m := 317)
        near_one_seed_range_at_2918_4_384
        (near_one_seed_part_range_append_at_2918 (part := 4) (start := 576) (n := 192) (m := 125)
          near_one_seed_range_at_2918_4_576
          near_one_seed_range_at_2918_4_768)))

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
