import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow36 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨36, by decide +kernel⟩

private theorem seedRow36_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow36 = true := by
  decide +kernel

private def seedRow37 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨37, by decide +kernel⟩

private theorem seedRow37_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow37 = true := by
  decide +kernel

private def seedRow38 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨38, by decide +kernel⟩

private theorem seedRow38_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow38 = true := by
  decide +kernel

private def seedRow39 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨39, by decide +kernel⟩

private theorem seedRow39_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow39 = true := by
  decide +kernel

private def seedRow40 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨40, by decide +kernel⟩

private theorem seedRow40_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow40 = true := by
  decide +kernel

private def seedRow41 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨41, by decide +kernel⟩

private theorem seedRow41_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow41 = true := by
  decide +kernel

private def seedRow42 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨42, by decide +kernel⟩

private theorem seedRow42_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow42).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow42) = true := by
  decide +kernel

private theorem seedRow42_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow42).drop 3).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow42) = true := by
  decide +kernel

private theorem seedRow42_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow42).drop 6).take 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow42) = true := by
  decide +kernel

private theorem seedRow42_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow42 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow42).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow42) = true
  refine all_of_verified_fourth_slice seedRow42_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow42).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow42) = true
  refine all_of_verified_fourth_slice seedRow42_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow42).drop 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow42) = true
  refine all_of_verified_fourth_slice seedRow42_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow42).drop 15).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow42) = true
  decide +kernel

private def seedRow43 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨43, by decide +kernel⟩

private theorem seedRow43_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow43 = true := by
  decide +kernel

theorem secondNear_suffix_slice_007 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 36).take 8).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow36_checked
  · exact seedRow37_checked
  · exact seedRow38_checked
  · exact seedRow39_checked
  · exact seedRow40_checked
  · exact seedRow41_checked
  · exact seedRow42_checked
  · exact seedRow43_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
