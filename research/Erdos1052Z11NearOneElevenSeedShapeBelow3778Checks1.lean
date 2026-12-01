import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_0_0 :
    nearOneSeedPartRangeCheckBelow3778 0 0 9 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_9 :
    nearOneSeedPartRangeCheckBelow3778 0 9 10 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_19 :
    nearOneSeedPartRangeCheckBelow3778 0 19 11 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_30 :
    nearOneSeedPartRangeCheckBelow3778 0 30 11 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_41 :
    nearOneSeedPartRangeCheckBelow3778 0 41 12 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_53 :
    nearOneSeedPartRangeCheckBelow3778 0 53 12 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_65 :
    nearOneSeedPartRangeCheckBelow3778 0 65 12 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_77 :
    nearOneSeedPartRangeCheckBelow3778 0 77 14 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_91 :
    nearOneSeedPartRangeCheckBelow3778 0 91 15 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_0_0 :
    nearOneSeedPartRangeCheckBelow3778 0 0 106 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 0) (start := 0) (n := 41) (m := 65)
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 0) (n := 19) (m := 22)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 0) (n := 9) (m := 10)
        near_one_seed_range_below_3778_0_0
        near_one_seed_range_below_3778_0_9)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 19) (n := 11) (m := 11)
        near_one_seed_range_below_3778_0_19
        near_one_seed_range_below_3778_0_30))
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 41) (n := 24) (m := 41)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 41) (n := 12) (m := 12)
        near_one_seed_range_below_3778_0_41
        near_one_seed_range_below_3778_0_53)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 65) (n := 12) (m := 29)
        near_one_seed_range_below_3778_0_65
        (near_one_seed_part_range_append_below_3778 (part := 0) (start := 77) (n := 14) (m := 15)
          near_one_seed_range_below_3778_0_77
          near_one_seed_range_below_3778_0_91))))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
