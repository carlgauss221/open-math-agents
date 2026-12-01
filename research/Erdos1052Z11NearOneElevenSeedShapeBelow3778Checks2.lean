import Erdos1052Z11NearOneElevenSeedShapeBelow3778Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3778_0_106 :
    nearOneSeedPartRangeCheckBelow3778 0 106 16 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_122 :
    nearOneSeedPartRangeCheckBelow3778 0 122 16 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_138 :
    nearOneSeedPartRangeCheckBelow3778 0 138 17 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_155 :
    nearOneSeedPartRangeCheckBelow3778 0 155 18 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_173 :
    nearOneSeedPartRangeCheckBelow3778 0 173 19 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_192 :
    nearOneSeedPartRangeCheckBelow3778 0 192 23 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_215 :
    nearOneSeedPartRangeCheckBelow3778 0 215 26 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_241 :
    nearOneSeedPartRangeCheckBelow3778 0 241 29 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3778_0_270 :
    nearOneSeedPartRangeCheckBelow3778 0 270 33 = true := by
  decide +kernel

theorem near_one_seed_fragment_below_3778_0_106 :
    nearOneSeedPartRangeCheckBelow3778 0 106 197 = true :=
  (near_one_seed_part_range_append_below_3778 (part := 0) (start := 106) (n := 67) (m := 130)
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 106) (n := 32) (m := 35)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 106) (n := 16) (m := 16)
        near_one_seed_range_below_3778_0_106
        near_one_seed_range_below_3778_0_122)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 138) (n := 17) (m := 18)
        near_one_seed_range_below_3778_0_138
        near_one_seed_range_below_3778_0_155))
    (near_one_seed_part_range_append_below_3778 (part := 0) (start := 173) (n := 42) (m := 88)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 173) (n := 19) (m := 23)
        near_one_seed_range_below_3778_0_173
        near_one_seed_range_below_3778_0_192)
      (near_one_seed_part_range_append_below_3778 (part := 0) (start := 215) (n := 26) (m := 62)
        near_one_seed_range_below_3778_0_215
        (near_one_seed_part_range_append_below_3778 (part := 0) (start := 241) (n := 29) (m := 33)
          near_one_seed_range_below_3778_0_241
          near_one_seed_range_below_3778_0_270))))

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
