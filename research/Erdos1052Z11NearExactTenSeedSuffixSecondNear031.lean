import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow206 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨206, by decide +kernel⟩

private theorem seedRow206_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow206 = true := by
  decide +kernel

private def seedRow207 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨207, by decide +kernel⟩

private theorem seedRow207_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow207).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow207) = true := by
  decide +kernel

private theorem seedRow207_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow207).drop 3).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow207) = true := by
  decide +kernel

private theorem seedRow207_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow207).drop 11).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow207) = true := by
  decide +kernel

private theorem seedRow207_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow207 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow207).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow207) = true
  refine all_of_verified_fourth_slice seedRow207_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow207).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow207) = true
  refine all_of_verified_fourth_slice seedRow207_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow207).drop 11).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow207) = true
  refine all_of_verified_fourth_slice seedRow207_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow207).drop 17).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow207) = true
  decide +kernel

private def seedRow208 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨208, by decide +kernel⟩

private theorem seedRow208_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow208 = true := by
  decide +kernel

private def seedRow209 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨209, by decide +kernel⟩

private theorem seedRow209_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow209 = true := by
  decide +kernel

private def seedRow210 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨210, by decide +kernel⟩

private theorem seedRow210_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow210 = true := by
  decide +kernel

theorem secondNear_suffix_slice_031 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 206).take 5).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow206_checked
  · exact seedRow207_checked
  · exact seedRow208_checked
  · exact seedRow209_checked
  · exact seedRow210_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
