import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_0_690 :
    nearOneSeedPartRangeCheckBelow3778 0 690 55 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_745 :
    nearOneSeedPartRangeCheckBelow3778 0 745 55 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_800 :
    nearOneSeedPartRangeCheckBelow3778 0 800 55 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_855 :
    nearOneSeedPartRangeCheckBelow3778 0 855 38 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_0_690 :
    nearOneSeedPartRangeCheckBelow3778 0 690 203 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 0) (start := 690) (n := 110) (m := 93)
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 690) (n := 55) (m := 55)
      near_one_seed_range_below_3778_0_690
      near_one_seed_range_below_3778_0_745)
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 800) (n := 55) (m := 38)
      near_one_seed_range_below_3778_0_800
      near_one_seed_range_below_3778_0_855))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
