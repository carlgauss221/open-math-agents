import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow87 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨87, by decide +kernel⟩

private theorem seedRow87_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow87 = true := by
  decide +kernel

private def seedRow88 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨88, by decide +kernel⟩

private theorem seedRow88_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow88 = true := by
  decide +kernel

private def seedRow89 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨89, by decide +kernel⟩

private theorem seedRow89_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow89 = true := by
  decide +kernel

private def seedRow90 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨90, by decide +kernel⟩

private theorem seedRow90_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow90 = true := by
  decide +kernel

private def seedRow91 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨91, by decide +kernel⟩

private theorem seedRow91_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow91 = true := by
  decide +kernel

private def seedRow92 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨92, by decide +kernel⟩

private theorem seedRow92_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow92).drop 0).take 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow92) = true := by
  decide +kernel

private theorem seedRow92_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow92).drop 3).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow92) = true := by
  decide +kernel

private theorem seedRow92_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow92).drop 7).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow92) = true := by
  decide +kernel

private theorem seedRow92_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow92 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow92).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow92) = true
  refine all_of_verified_fourth_slice seedRow92_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow92).drop 3).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow92) = true
  refine all_of_verified_fourth_slice seedRow92_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow92).drop 7).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow92) = true
  refine all_of_verified_fourth_slice seedRow92_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow92).drop 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow92) = true
  decide +kernel

theorem secondNear_suffix_slice_015 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 87).take 6).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow87_checked
  · exact seedRow88_checked
  · exact seedRow89_checked
  · exact seedRow90_checked
  · exact seedRow91_checked
  · exact seedRow92_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
