import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_4_0 :
    nearOneSeedPartRangeCheckBelow3778 4 0 120 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_4_120 :
    nearOneSeedPartRangeCheckBelow3778 4 120 120 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_4_240 :
    nearOneSeedPartRangeCheckBelow3778 4 240 120 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_4_360 :
    nearOneSeedPartRangeCheckBelow3778 4 360 134 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_4_494 :
    nearOneSeedPartRangeCheckBelow3778 4 494 233 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_4_727 :
    nearOneSeedPartRangeCheckBelow3778 4 727 166 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_4_0 :
    nearOneSeedPartRangeCheckBelow3778 4 0 893 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 4) (start := 0) (n := 360) (m := 533)
    (near_one_seed_part_range_append_below_3778 (part := 4) (start := 0) (n := 120) (m := 240)
      near_one_seed_range_below_3778_4_0
      (near_one_seed_part_range_append_below_3778 (part := 4) (start := 120) (n := 120) (m := 120)
        near_one_seed_range_below_3778_4_120
        near_one_seed_range_below_3778_4_240))
    (near_one_seed_part_range_append_below_3778 (part := 4) (start := 360) (n := 134) (m := 399)
      near_one_seed_range_below_3778_4_360
      (near_one_seed_part_range_append_below_3778 (part := 4) (start := 494) (n := 233) (m := 166)
        near_one_seed_range_below_3778_4_494
        near_one_seed_range_below_3778_4_727)))

private theorem near_one_seed_range_below_3778_5_0 :
    nearOneSeedPartRangeCheckBelow3778 5 0 629 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_5_629 :
    nearOneSeedPartRangeCheckBelow3778 5 629 265 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_5_0 :
    nearOneSeedPartRangeCheckBelow3778 5 0 894 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 5) (start := 0) (n := 629) (m := 265)
    near_one_seed_range_below_3778_5_0
    near_one_seed_range_below_3778_5_629)

private theorem near_one_seed_range_below_3778_6_0 :
    nearOneSeedPartRangeCheckBelow3778 6 0 720 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_6_720 :
    nearOneSeedPartRangeCheckBelow3778 6 720 174 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_6_0 :
    nearOneSeedPartRangeCheckBelow3778 6 0 894 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 6) (start := 0) (n := 720) (m := 174)
    near_one_seed_range_below_3778_6_0
    near_one_seed_range_below_3778_6_720)

private theorem near_one_seed_range_below_3778_7_0 :
    nearOneSeedPartRangeCheckBelow3778 7 0 720 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_7_720 :
    nearOneSeedPartRangeCheckBelow3778 7 720 174 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_7_0 :
    nearOneSeedPartRangeCheckBelow3778 7 0 894 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 7) (start := 0) (n := 720) (m := 174)
    near_one_seed_range_below_3778_7_0
    near_one_seed_range_below_3778_7_720)

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
