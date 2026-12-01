import Erdos1052Z11NearOneElevenSeedShapeBelow3242Base

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3242

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_below_3242_5_0 :
    nearOneSeedPartRangeCheckBelow3242 5 0 447 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_5_447 :
    nearOneSeedPartRangeCheckBelow3242 5 447 447 = true := by
  decide +kernel

theorem near_one_seed_part_below_3242_5 :
    nearOneSeedParts[5]!.all nearOneSeedParentCheckBelow3242 = true :=
  near_one_seed_part_checked_below_3242 (i := 5) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3242 (part := 5) (start := 0) (n := 447) (m := 447)
      near_one_seed_range_below_3242_5_0
      near_one_seed_range_below_3242_5_447)

private theorem near_one_seed_range_below_3242_6_0 :
    nearOneSeedPartRangeCheckBelow3242 6 0 447 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_6_447 :
    nearOneSeedPartRangeCheckBelow3242 6 447 447 = true := by
  decide +kernel

theorem near_one_seed_part_below_3242_6 :
    nearOneSeedParts[6]!.all nearOneSeedParentCheckBelow3242 = true :=
  near_one_seed_part_checked_below_3242 (i := 6) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3242 (part := 6) (start := 0) (n := 447) (m := 447)
      near_one_seed_range_below_3242_6_0
      near_one_seed_range_below_3242_6_447)

private theorem near_one_seed_range_below_3242_7_0 :
    nearOneSeedPartRangeCheckBelow3242 7 0 447 = true := by
  decide +kernel

private theorem near_one_seed_range_below_3242_7_447 :
    nearOneSeedPartRangeCheckBelow3242 7 447 447 = true := by
  decide +kernel

theorem near_one_seed_part_below_3242_7 :
    nearOneSeedParts[7]!.all nearOneSeedParentCheckBelow3242 = true :=
  near_one_seed_part_checked_below_3242 (i := 7) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_below_3242 (part := 7) (start := 0) (n := 447) (m := 447)
      near_one_seed_range_below_3242_7_0
      near_one_seed_range_below_3242_7_447)

end OMA.Erdos1052Z11ElevenSeedShapesBelow3242
