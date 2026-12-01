import Erdos1052Z11NearOneElevenSeedShapeAt2918Base

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open OMA.Erdos1052Z11NearOneSeedShapeBelow2362 (nearOneSeedParts)

set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 16000

private theorem near_one_seed_range_at_2918_0_0 :
    nearOneSeedPartRangeCheckAt2918 0 0 32 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_32 :
    nearOneSeedPartRangeCheckAt2918 0 32 32 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_64 :
    nearOneSeedPartRangeCheckAt2918 0 64 40 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_104 :
    nearOneSeedPartRangeCheckAt2918 0 104 48 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_152 :
    nearOneSeedPartRangeCheckAt2918 0 152 56 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_208 :
    nearOneSeedPartRangeCheckAt2918 0 208 64 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_272 :
    nearOneSeedPartRangeCheckAt2918 0 272 80 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_352 :
    nearOneSeedPartRangeCheckAt2918 0 352 96 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_448 :
    nearOneSeedPartRangeCheckAt2918 0 448 112 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_560 :
    nearOneSeedPartRangeCheckAt2918 0 560 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_688 :
    nearOneSeedPartRangeCheckAt2918 0 688 128 = true := by
  decide +kernel

private theorem near_one_seed_range_at_2918_0_816 :
    nearOneSeedPartRangeCheckAt2918 0 816 77 = true := by
  decide +kernel

theorem near_one_seed_part_at_2918_0 :
    nearOneSeedParts[0]!.all nearOneSeedParentCheckAt2918 = true :=
  near_one_seed_part_checked_at_2918 (i := 0) (n := 893) (by decide +kernel)
    (near_one_seed_part_range_append_at_2918 (part := 0) (start := 0) (n := 272) (m := 621)
      (near_one_seed_part_range_append_at_2918 (part := 0) (start := 0) (n := 104) (m := 168)
        (near_one_seed_part_range_append_at_2918 (part := 0) (start := 0) (n := 32) (m := 72)
          near_one_seed_range_at_2918_0_0
          (near_one_seed_part_range_append_at_2918 (part := 0) (start := 32) (n := 32) (m := 40)
            near_one_seed_range_at_2918_0_32
            near_one_seed_range_at_2918_0_64))
        (near_one_seed_part_range_append_at_2918 (part := 0) (start := 104) (n := 48) (m := 120)
          near_one_seed_range_at_2918_0_104
          (near_one_seed_part_range_append_at_2918 (part := 0) (start := 152) (n := 56) (m := 64)
            near_one_seed_range_at_2918_0_152
            near_one_seed_range_at_2918_0_208)))
      (near_one_seed_part_range_append_at_2918 (part := 0) (start := 272) (n := 288) (m := 333)
        (near_one_seed_part_range_append_at_2918 (part := 0) (start := 272) (n := 80) (m := 208)
          near_one_seed_range_at_2918_0_272
          (near_one_seed_part_range_append_at_2918 (part := 0) (start := 352) (n := 96) (m := 112)
            near_one_seed_range_at_2918_0_352
            near_one_seed_range_at_2918_0_448))
        (near_one_seed_part_range_append_at_2918 (part := 0) (start := 560) (n := 128) (m := 205)
          near_one_seed_range_at_2918_0_560
          (near_one_seed_part_range_append_at_2918 (part := 0) (start := 688) (n := 128) (m := 77)
            near_one_seed_range_at_2918_0_688
            near_one_seed_range_at_2918_0_816))))

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
