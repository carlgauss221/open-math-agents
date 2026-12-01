import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_2_0 :
    nearOneSeedPartRangeCheckBelow3778 2 0 65 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_65 :
    nearOneSeedPartRangeCheckBelow3778 2 65 69 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_134 :
    nearOneSeedPartRangeCheckBelow3778 2 134 80 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_214 :
    nearOneSeedPartRangeCheckBelow3778 2 214 80 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_294 :
    nearOneSeedPartRangeCheckBelow3778 2 294 80 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_374 :
    nearOneSeedPartRangeCheckBelow3778 2 374 80 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_454 :
    nearOneSeedPartRangeCheckBelow3778 2 454 80 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_2_534 :
    nearOneSeedPartRangeCheckBelow3778 2 534 80 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_2_0 :
    nearOneSeedPartRangeCheckBelow3778 2 0 614 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 2) (start := 0) (n := 294) (m := 320)
    (near_one_seed_part_range_append_below_3778 (part := 2) (start := 0) (n := 134) (m := 160)
      (near_one_seed_part_range_append_below_3778 (part := 2) (start := 0) (n := 65) (m := 69)
        near_one_seed_range_below_3778_2_0
        near_one_seed_range_below_3778_2_65)
      (near_one_seed_part_range_append_below_3778 (part := 2) (start := 134) (n := 80) (m := 80)
        near_one_seed_range_below_3778_2_134
        near_one_seed_range_below_3778_2_214))
    (near_one_seed_part_range_append_below_3778 (part := 2) (start := 294) (n := 160) (m := 160)
      (near_one_seed_part_range_append_below_3778 (part := 2) (start := 294) (n := 80) (m := 80)
        near_one_seed_range_below_3778_2_294
        near_one_seed_range_below_3778_2_374)
      (near_one_seed_part_range_append_below_3778 (part := 2) (start := 454) (n := 80) (m := 80)
        near_one_seed_range_below_3778_2_454
        near_one_seed_range_below_3778_2_534)))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
