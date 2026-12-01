import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_1_0 :
    nearOneSeedPartRangeCheckBelow3778 1 0 55 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_55 :
    nearOneSeedPartRangeCheckBelow3778 1 55 60 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_115 :
    nearOneSeedPartRangeCheckBelow3778 1 115 62 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_177 :
    nearOneSeedPartRangeCheckBelow3778 1 177 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_242 :
    nearOneSeedPartRangeCheckBelow3778 1 242 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_307 :
    nearOneSeedPartRangeCheckBelow3778 1 307 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_372 :
    nearOneSeedPartRangeCheckBelow3778 1 372 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_1_437 :
    nearOneSeedPartRangeCheckBelow3778 1 437 65 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_1_0 :
    nearOneSeedPartRangeCheckBelow3778 1 0 502 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 1) (start := 0) (n := 242) (m := 260)
    (near_one_seed_part_range_append_below_3778 (part := 1) (start := 0) (n := 115) (m := 127)
      (near_one_seed_part_range_append_below_3778 (part := 1) (start := 0) (n := 55) (m := 60)
        near_one_seed_range_below_3778_1_0
        near_one_seed_range_below_3778_1_55)
      (near_one_seed_part_range_append_below_3778 (part := 1) (start := 115) (n := 62) (m := 65)
        near_one_seed_range_below_3778_1_115
        near_one_seed_range_below_3778_1_177))
    (near_one_seed_part_range_append_below_3778 (part := 1) (start := 242) (n := 130) (m := 130)
      (near_one_seed_part_range_append_below_3778 (part := 1) (start := 242) (n := 65) (m := 65)
        near_one_seed_range_below_3778_1_242
        near_one_seed_range_below_3778_1_307)
      (near_one_seed_part_range_append_below_3778 (part := 1) (start := 372) (n := 65) (m := 65)
        near_one_seed_range_below_3778_1_372
        near_one_seed_range_below_3778_1_437)))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
