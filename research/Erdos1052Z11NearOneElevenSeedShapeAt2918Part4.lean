import Erdos1052Z11NearOneElevenSeedShapeAt2918Base

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_at_2918_5_0 :
    nearOneSeedPartRangeCheckAt2918 5 0 447 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_5_447 :
    nearOneSeedPartRangeCheckAt2918 5 447 447 = true := by
  decide +kernel

theorem near_one_seed_part_at_2918_5 :
    nearOneSeedParts[5]!.all nearOneSeedParentCheckAt2918 = true :=
  near_one_seed_part_checked_at_2918 (i := 5) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_at_2918 (part := 5) (start := 0) (n := 447) (m := 447)
      near_one_seed_range_at_2918_5_0
      near_one_seed_range_at_2918_5_447)

private theorem near_one_seed_range_at_2918_6_0 :
    nearOneSeedPartRangeCheckAt2918 6 0 447 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_6_447 :
    nearOneSeedPartRangeCheckAt2918 6 447 447 = true := by
  decide +kernel

theorem near_one_seed_part_at_2918_6 :
    nearOneSeedParts[6]!.all nearOneSeedParentCheckAt2918 = true :=
  near_one_seed_part_checked_at_2918 (i := 6) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_at_2918 (part := 6) (start := 0) (n := 447) (m := 447)
      near_one_seed_range_at_2918_6_0
      near_one_seed_range_at_2918_6_447)

private theorem near_one_seed_range_at_2918_7_0 :
    nearOneSeedPartRangeCheckAt2918 7 0 447 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_7_447 :
    nearOneSeedPartRangeCheckAt2918 7 447 447 = true := by
  decide +kernel

theorem near_one_seed_part_at_2918_7 :
    nearOneSeedParts[7]!.all nearOneSeedParentCheckAt2918 = true :=
  near_one_seed_part_checked_at_2918 (i := 7) (n := 894) (by decide +kernel)
    (near_one_seed_part_range_append_at_2918 (part := 7) (start := 0) (n := 447) (m := 447)
      near_one_seed_range_at_2918_7_0
      near_one_seed_range_at_2918_7_447)

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
