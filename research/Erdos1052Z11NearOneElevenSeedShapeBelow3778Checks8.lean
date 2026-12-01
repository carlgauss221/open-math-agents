import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_2_614 :
    nearOneSeedPartRangeCheckBelow3778 2 614 80 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_694 :
    nearOneSeedPartRangeCheckBelow3778 2 694 80 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_774 :
    nearOneSeedPartRangeCheckBelow3778 2 774 85 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_859 :
    nearOneSeedPartRangeCheckBelow3778 2 859 35 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_2_614 :
    nearOneSeedPartRangeCheckBelow3778 2 614 280 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 2) (start := 614) (n := 160) (m := 120)
    (near_one_seed_part_range_append_below_3778 (part := 2) (start := 614) (n := 80) (m := 80)
      near_one_seed_range_below_3778_2_614
      near_one_seed_range_below_3778_2_694)
    (near_one_seed_part_range_append_below_3778 (part := 2) (start := 774) (n := 85) (m := 35)
      near_one_seed_range_below_3778_2_774
      near_one_seed_range_below_3778_2_859))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
