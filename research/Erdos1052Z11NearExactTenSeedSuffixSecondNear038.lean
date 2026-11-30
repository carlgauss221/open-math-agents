import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow249 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨249, by decide +kernel⟩

private theorem seedRow249_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow249 = true := by
  decide +kernel

private def seedRow250 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨250, by decide +kernel⟩

private theorem seedRow250_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow250 = true := by
  decide +kernel

private def seedRow251 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨251, by decide +kernel⟩

private theorem seedRow251_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow251).drop 0).take 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow251) = true := by
  decide +kernel

private theorem seedRow251_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow251).drop 4).take 8).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow251) = true := by
  decide +kernel

private theorem seedRow251_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow251).drop 12).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow251) = true := by
  decide +kernel

private theorem seedRow251_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow251 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow251).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow251) = true
  refine all_of_verified_fourth_slice seedRow251_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow251).drop 4).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow251) = true
  refine all_of_verified_fourth_slice seedRow251_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow251).drop 12).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow251) = true
  refine all_of_verified_fourth_slice seedRow251_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow251).drop 17).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow251) = true
  decide +kernel

private def seedRow252 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨252, by decide +kernel⟩

private theorem seedRow252_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow252 = true := by
  decide +kernel

private def seedRow253 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨253, by decide +kernel⟩

private theorem seedRow253_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow253 = true := by
  decide +kernel

theorem secondNear_suffix_slice_038 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 249).take 5).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow249_checked
  · exact seedRow250_checked
  · exact seedRow251_checked
  · exact seedRow252_checked
  · exact seedRow253_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
