import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow122 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨122, by decide +kernel⟩

private theorem seedRow122_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow122).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow122) = true := by
  decide +kernel

private theorem seedRow122_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow122).drop 3).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow122) = true := by
  decide +kernel

private theorem seedRow122_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow122).drop 11).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow122) = true := by
  decide +kernel

private theorem seedRow122_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow122 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow122).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow122) = true
  refine all_of_verified_fourth_slice seedRow122_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow122).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow122) = true
  refine all_of_verified_fourth_slice seedRow122_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow122).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow122) = true
  refine all_of_verified_fourth_slice seedRow122_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow122).drop 16).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow122) = true
  decide +kernel

private def seedRow123 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨123, by decide +kernel⟩

private theorem seedRow123_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow123).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow123) = true := by
  decide +kernel

private theorem seedRow123_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow123).drop 3).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow123) = true := by
  decide +kernel

private theorem seedRow123_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow123).drop 11).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow123) = true := by
  decide +kernel

private theorem seedRow123_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow123 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow123).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow123) = true
  refine all_of_verified_fourth_slice seedRow123_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow123).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow123) = true
  refine all_of_verified_fourth_slice seedRow123_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow123).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow123) = true
  refine all_of_verified_fourth_slice seedRow123_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow123).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow123) = true
  decide +kernel

private def seedRow124 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨124, by decide +kernel⟩

private theorem seedRow124_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow124 = true := by
  decide +kernel

private def seedRow125 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨125, by decide +kernel⟩

private theorem seedRow125_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow125 = true := by
  decide +kernel

private def seedRow126 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨126, by decide +kernel⟩

private theorem seedRow126_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow126 = true := by
  decide +kernel

theorem secondNear_suffix_slice_022 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 122).take 5).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow122_checked
  · exact seedRow123_checked
  · exact seedRow124_checked
  · exact seedRow125_checked
  · exact seedRow126_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
