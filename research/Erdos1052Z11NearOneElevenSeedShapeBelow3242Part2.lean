import Erdos1052Z11NearOneElevenSeedShapeBelow3242Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3242

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3242_1_0 :
    nearOneSeedPartRangeCheckBelow3242 1 0 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_1_128 :
    nearOneSeedPartRangeCheckBelow3242 1 128 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_1_256 :
    nearOneSeedPartRangeCheckBelow3242 1 256 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_1_384 :
    nearOneSeedPartRangeCheckBelow3242 1 384 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_1_512 :
    nearOneSeedPartRangeCheckBelow3242 1 512 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_1_640 :
    nearOneSeedPartRangeCheckBelow3242 1 640 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_1_768 :
    nearOneSeedPartRangeCheckBelow3242 1 768 126 = true := by
  decide +kernel

theorem near_one_seed_part_below_3242_1 :
    nearOneSeedParts[1]!.all nearOneSeedParentCheckBelow3242 = true :=
  near_one_seed_part_checked_below_3242 (i := 1) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3242 (part := 1) (start := 0) (n := 384) (m := 510)
      (near_one_seed_part_range_append_below_3242 (part := 1) (start := 0) (n := 128) (m := 256)
        near_one_seed_range_below_3242_1_0
        (near_one_seed_part_range_append_below_3242 (part := 1) (start := 128) (n := 128) (m := 128)
          near_one_seed_range_below_3242_1_128
          near_one_seed_range_below_3242_1_256))
      (near_one_seed_part_range_append_below_3242 (part := 1) (start := 384) (n := 256) (m := 254)
        (near_one_seed_part_range_append_below_3242 (part := 1) (start := 384) (n := 128) (m := 128)
          near_one_seed_range_below_3242_1_384
          near_one_seed_range_below_3242_1_512)
        (near_one_seed_part_range_append_below_3242 (part := 1) (start := 640) (n := 128) (m := 126)
          near_one_seed_range_below_3242_1_640
          near_one_seed_range_below_3242_1_768)))

private theorem near_one_seed_range_below_3242_2_0 :
    nearOneSeedPartRangeCheckBelow3242 2 0 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_2_128 :
    nearOneSeedPartRangeCheckBelow3242 2 128 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_2_256 :
    nearOneSeedPartRangeCheckBelow3242 2 256 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_2_384 :
    nearOneSeedPartRangeCheckBelow3242 2 384 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_2_512 :
    nearOneSeedPartRangeCheckBelow3242 2 512 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_2_640 :
    nearOneSeedPartRangeCheckBelow3242 2 640 128 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_2_768 :
    nearOneSeedPartRangeCheckBelow3242 2 768 126 = true := by
  decide +kernel

theorem near_one_seed_part_below_3242_2 :
    nearOneSeedParts[2]!.all nearOneSeedParentCheckBelow3242 = true :=
  near_one_seed_part_checked_below_3242 (i := 2) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3242 (part := 2) (start := 0) (n := 384) (m := 510)
      (near_one_seed_part_range_append_below_3242 (part := 2) (start := 0) (n := 128) (m := 256)
        near_one_seed_range_below_3242_2_0
        (near_one_seed_part_range_append_below_3242 (part := 2) (start := 128) (n := 128) (m := 128)
          near_one_seed_range_below_3242_2_128
          near_one_seed_range_below_3242_2_256))
      (near_one_seed_part_range_append_below_3242 (part := 2) (start := 384) (n := 256) (m := 254)
        (near_one_seed_part_range_append_below_3242 (part := 2) (start := 384) (n := 128) (m := 128)
          near_one_seed_range_below_3242_2_384
          near_one_seed_range_below_3242_2_512)
        (near_one_seed_part_range_append_below_3242 (part := 2) (start := 640) (n := 128) (m := 126)
          near_one_seed_range_below_3242_2_640
          near_one_seed_range_below_3242_2_768)))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3242
