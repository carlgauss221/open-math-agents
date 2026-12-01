import Erdos1052Z11NearOneElevenSeedShapeBelow3166Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3166

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3166_1_0 :
    nearOneSeedPartRangeCheckBelow3166 1 0 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_1_128 :
    nearOneSeedPartRangeCheckBelow3166 1 128 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_1_256 :
    nearOneSeedPartRangeCheckBelow3166 1 256 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_1_384 :
    nearOneSeedPartRangeCheckBelow3166 1 384 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_1_512 :
    nearOneSeedPartRangeCheckBelow3166 1 512 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_1_640 :
    nearOneSeedPartRangeCheckBelow3166 1 640 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_1_768 :
    nearOneSeedPartRangeCheckBelow3166 1 768 126 = true := by
  decide +kernel

theorem near_one_seed_part_below_3166_1 :
    nearOneSeedParts[1]!.all nearOneSeedParentCheckBelow3166 = true :=
  near_one_seed_part_checked_below_3166 (i := 1) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3166 (part := 1) (start := 0) (n := 384) (m := 510)
      (near_one_seed_part_range_append_below_3166 (part := 1) (start := 0) (n := 128) (m := 256)
        near_one_seed_range_below_3166_1_0
        (near_one_seed_part_range_append_below_3166 (part := 1) (start := 128) (n := 128) (m := 128)
          near_one_seed_range_below_3166_1_128
          near_one_seed_range_below_3166_1_256))
      (near_one_seed_part_range_append_below_3166 (part := 1) (start := 384) (n := 256) (m := 254)
        (near_one_seed_part_range_append_below_3166 (part := 1) (start := 384) (n := 128) (m := 128)
          near_one_seed_range_below_3166_1_384
          near_one_seed_range_below_3166_1_512)
        (near_one_seed_part_range_append_below_3166 (part := 1) (start := 640) (n := 128) (m := 126)
          near_one_seed_range_below_3166_1_640
          near_one_seed_range_below_3166_1_768)))

private theorem near_one_seed_range_below_3166_2_0 :
    nearOneSeedPartRangeCheckBelow3166 2 0 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_2_128 :
    nearOneSeedPartRangeCheckBelow3166 2 128 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_2_256 :
    nearOneSeedPartRangeCheckBelow3166 2 256 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_2_384 :
    nearOneSeedPartRangeCheckBelow3166 2 384 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_2_512 :
    nearOneSeedPartRangeCheckBelow3166 2 512 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_2_640 :
    nearOneSeedPartRangeCheckBelow3166 2 640 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3166_2_768 :
    nearOneSeedPartRangeCheckBelow3166 2 768 126 = true := by
  decide +kernel

theorem near_one_seed_part_below_3166_2 :
    nearOneSeedParts[2]!.all nearOneSeedParentCheckBelow3166 = true :=
  near_one_seed_part_checked_below_3166 (i := 2) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3166 (part := 2) (start := 0) (n := 384) (m := 510)
      (near_one_seed_part_range_append_below_3166 (part := 2) (start := 0) (n := 128) (m := 256)
        near_one_seed_range_below_3166_2_0
        (near_one_seed_part_range_append_below_3166 (part := 2) (start := 128) (n := 128) (m := 128)
          near_one_seed_range_below_3166_2_128
          near_one_seed_range_below_3166_2_256))
      (near_one_seed_part_range_append_below_3166 (part := 2) (start := 384) (n := 256) (m := 254)
        (near_one_seed_part_range_append_below_3166 (part := 2) (start := 384) (n := 128) (m := 128)
          near_one_seed_range_below_3166_2_384
          near_one_seed_range_below_3166_2_512)
        (near_one_seed_part_range_append_below_3166 (part := 2) (start := 640) (n := 128) (m := 126)
          near_one_seed_range_below_3166_2_640
          near_one_seed_range_below_3166_2_768)))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3166
