import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow287 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨287, by decide +kernel⟩

private theorem seedRow287_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow287).drop 0).take 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow287) = true := by
  decide +kernel

private theorem seedRow287_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow287).drop 2).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow287) = true := by
  decide +kernel

private theorem seedRow287_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow287).drop 6).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow287) = true := by
  decide +kernel

private theorem seedRow287_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow287 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow287).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow287) = true
  refine all_of_verified_fourth_slice seedRow287_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow287).drop 2).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow287) = true
  refine all_of_verified_fourth_slice seedRow287_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow287).drop 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow287) = true
  refine all_of_verified_fourth_slice seedRow287_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow287).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow287) = true
  decide +kernel

private def seedRow288 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨288, by decide +kernel⟩

private theorem seedRow288_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow288 = true := by
  decide +kernel

private def seedRow289 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨289, by decide +kernel⟩

private theorem seedRow289_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow289 = true := by
  decide +kernel

private def seedRow290 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨290, by decide +kernel⟩

private theorem seedRow290_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow290 = true := by
  decide +kernel

private def seedRow291 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨291, by decide +kernel⟩

private theorem seedRow291_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow291 = true := by
  decide +kernel

private def seedRow292 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨292, by decide +kernel⟩

private theorem seedRow292_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow292 = true := by
  decide +kernel

theorem secondNear_suffix_slice_043 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 287).take 6).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow287_checked
  · exact seedRow288_checked
  · exact seedRow289_checked
  · exact seedRow290_checked
  · exact seedRow291_checked
  · exact seedRow292_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
