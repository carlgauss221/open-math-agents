import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_0_303 :
    nearOneSeedPartRangeCheckBelow3778 0 303 42 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_345 :
    nearOneSeedPartRangeCheckBelow3778 0 345 45 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_390 :
    nearOneSeedPartRangeCheckBelow3778 0 390 45 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_435 :
    nearOneSeedPartRangeCheckBelow3778 0 435 45 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_480 :
    nearOneSeedPartRangeCheckBelow3778 0 480 47 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_527 :
    nearOneSeedPartRangeCheckBelow3778 0 527 53 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_580 :
    nearOneSeedPartRangeCheckBelow3778 0 580 55 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_635 :
    nearOneSeedPartRangeCheckBelow3778 0 635 55 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_0_303 :
    nearOneSeedPartRangeCheckBelow3778 0 303 387 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 0) (start := 303) (n := 177) (m := 210)
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 303) (n := 87) (m := 90)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 303) (n := 42) (m := 45)
        near_one_seed_range_below_3778_0_303
        near_one_seed_range_below_3778_0_345)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 390) (n := 45) (m := 45)
        near_one_seed_range_below_3778_0_390
        near_one_seed_range_below_3778_0_435))
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 480) (n := 100) (m := 110)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 480) (n := 47) (m := 53)
        near_one_seed_range_below_3778_0_480
        near_one_seed_range_below_3778_0_527)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 580) (n := 55) (m := 55)
        near_one_seed_range_below_3778_0_580
        near_one_seed_range_below_3778_0_635)))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
