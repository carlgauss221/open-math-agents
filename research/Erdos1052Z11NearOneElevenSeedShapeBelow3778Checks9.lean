import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_3_0 :
    nearOneSeedPartRangeCheckBelow3778 3 0 90 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_90 :
    nearOneSeedPartRangeCheckBelow3778 3 90 90 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_180 :
    nearOneSeedPartRangeCheckBelow3778 3 180 90 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_270 :
    nearOneSeedPartRangeCheckBelow3778 3 270 90 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_360 :
    nearOneSeedPartRangeCheckBelow3778 3 360 90 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_450 :
    nearOneSeedPartRangeCheckBelow3778 3 450 96 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_546 :
    nearOneSeedPartRangeCheckBelow3778 3 546 102 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_648 :
    nearOneSeedPartRangeCheckBelow3778 3 648 114 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_3_0 :
    nearOneSeedPartRangeCheckBelow3778 3 0 762 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 3) (start := 0) (n := 360) (m := 402)
    (near_one_seed_part_range_append_below_3778 (part := 3) (start := 0) (n := 180) (m := 180)
      (near_one_seed_part_range_append_below_3778 (part := 3) (start := 0) (n := 90) (m := 90)
        near_one_seed_range_below_3778_3_0
        near_one_seed_range_below_3778_3_90)
      (near_one_seed_part_range_append_below_3778 (part := 3) (start := 180) (n := 90) (m := 90)
        near_one_seed_range_below_3778_3_180
        near_one_seed_range_below_3778_3_270))
    (near_one_seed_part_range_append_below_3778 (part := 3) (start := 360) (n := 186) (m := 216)
      (near_one_seed_part_range_append_below_3778 (part := 3) (start := 360) (n := 90) (m := 96)
        near_one_seed_range_below_3778_3_360
        near_one_seed_range_below_3778_3_450)
      (near_one_seed_part_range_append_below_3778 (part := 3) (start := 546) (n := 102) (m := 114)
        near_one_seed_range_below_3778_3_546
        near_one_seed_range_below_3778_3_648)))

private theorem near_one_seed_range_below_3778_3_762 :
    nearOneSeedPartRangeCheckBelow3778 3 762 120 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_3_882 :
    nearOneSeedPartRangeCheckBelow3778 3 882 12 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_3_762 :
    nearOneSeedPartRangeCheckBelow3778 3 762 132 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 3) (start := 762) (n := 120) (m := 12)
    near_one_seed_range_below_3778_3_762
    near_one_seed_range_below_3778_3_882)

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
