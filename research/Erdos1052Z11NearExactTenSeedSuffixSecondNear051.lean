import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow359 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨359, by decide +kernel⟩

private theorem seedRow359_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow359 = true := by
  decide +kernel

private def seedRow360 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨360, by decide +kernel⟩

private theorem seedRow360_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow360).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow360) = true := by
  decide +kernel

private theorem seedRow360_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow360).drop 3).take 10).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow360) = true := by
  decide +kernel

private theorem seedRow360_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow360).drop 13).take 1).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow360) = true := by
  decide +kernel

private theorem seedRow360_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow360 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow360).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow360) = true
  refine all_of_verified_fourth_slice seedRow360_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow360).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow360) = true
  refine all_of_verified_fourth_slice seedRow360_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow360).drop 13).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow360) = true
  refine all_of_verified_fourth_slice seedRow360_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow360).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow360) = true
  decide +kernel

private def seedRow361 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨361, by decide +kernel⟩

private theorem seedRow361_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow361 = true := by
  decide +kernel

private def seedRow362 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨362, by decide +kernel⟩

private theorem seedRow362_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow362 = true := by
  decide +kernel

private def seedRow363 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨363, by decide +kernel⟩

private theorem seedRow363_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow363 = true := by
  decide +kernel

private def seedRow364 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨364, by decide +kernel⟩

private theorem seedRow364_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow364 = true := by
  decide +kernel

private def seedRow365 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨365, by decide +kernel⟩

private theorem seedRow365_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow365 = true := by
  decide +kernel

private def seedRow366 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨366, by decide +kernel⟩

private theorem seedRow366_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow366 = true := by
  decide +kernel

theorem secondNear_suffix_slice_051 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 359).take 8).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow359_checked
  · exact seedRow360_checked
  · exact seedRow361_checked
  · exact seedRow362_checked
  · exact seedRow363_checked
  · exact seedRow364_checked
  · exact seedRow365_checked
  · exact seedRow366_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
