import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_1_502 :
    nearOneSeedPartRangeCheckBelow3778 1 502 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_567 :
    nearOneSeedPartRangeCheckBelow3778 1 567 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_632 :
    nearOneSeedPartRangeCheckBelow3778 1 632 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_697 :
    nearOneSeedPartRangeCheckBelow3778 1 697 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_762 :
    nearOneSeedPartRangeCheckBelow3778 1 762 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_827 :
    nearOneSeedPartRangeCheckBelow3778 1 827 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_892 :
    nearOneSeedPartRangeCheckBelow3778 1 892 2 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_1_502 :
    nearOneSeedPartRangeCheckBelow3778 1 502 392 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 1) (start := 502) (n := 195) (m := 197)
    (near_one_seed_part_range_append_below_3778 (part := 1) (start := 502) (n := 65) (m := 130)
      near_one_seed_range_below_3778_1_502
      (near_one_seed_part_range_append_below_3778 (part := 1) (start := 567) (n := 65) (m := 65)
        near_one_seed_range_below_3778_1_567
        near_one_seed_range_below_3778_1_632))
    (near_one_seed_part_range_append_below_3778 (part := 1) (start := 697) (n := 130) (m := 67)
      (near_one_seed_part_range_append_below_3778 (part := 1) (start := 697) (n := 65) (m := 65)
        near_one_seed_range_below_3778_1_697
        near_one_seed_range_below_3778_1_762)
      (near_one_seed_part_range_append_below_3778 (part := 1) (start := 827) (n := 65) (m := 2)
        near_one_seed_range_below_3778_1_827
        near_one_seed_range_below_3778_1_892)))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
