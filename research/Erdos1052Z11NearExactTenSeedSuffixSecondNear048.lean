import Erdos1052Z11NearExactTenSeedFourthSlice

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

set_option maxRecDepth 42000
set_option maxHeartbeats 0

private def seedRow323 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨323, by decide +kernel⟩

private theorem seedRow323_part0 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow323).drop 0).take 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow323) = true := by
  decide +kernel

private theorem seedRow323_part1 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow323).drop 5).take 9).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow323) = true := by
  decide +kernel

private theorem seedRow323_part2 :
    (((seedFourthList 57541523968855453 25364273089539473407 seedRow323).drop 14).take 6).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow323) = true := by
  decide +kernel

private theorem seedRow323_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow323 = true := by
  apply full_head_of_fourth_checks (by decide +kernel)
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow323).drop 0).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow323) = true
  refine all_of_verified_fourth_slice seedRow323_part0 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow323).drop 5).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow323) = true
  refine all_of_verified_fourth_slice seedRow323_part1 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow323).drop 14).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow323) = true
  refine all_of_verified_fourth_slice seedRow323_part2 ?_
  change ((seedFourthList 57541523968855453 25364273089539473407 seedRow323).drop 20).all (seedFourthTest 57541523968855453 25364273089539473407 seedRow323) = true
  decide +kernel

private def seedRow324 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨324, by decide +kernel⟩

private theorem seedRow324_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow324 = true := by
  decide +kernel

private def seedRow325 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨325, by decide +kernel⟩

private theorem seedRow325_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow325 = true := by
  decide +kernel

private def seedRow326 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨326, by decide +kernel⟩

private theorem seedRow326_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow326 = true := by
  decide +kernel

private def seedRow327 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨327, by decide +kernel⟩

private theorem seedRow327_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow327 = true := by
  decide +kernel

private def seedRow328 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨328, by decide +kernel⟩

private theorem seedRow328_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow328 = true := by
  decide +kernel

private def seedRow329 : SeedHeadRow :=
  (seedHeadRows 57541523968855453 25364273089539473407).get ⟨329, by decide +kernel⟩

private theorem seedRow329_checked : fullHeadCheck 57541523968855453 25364273089539473407 seedRow329 = true := by
  decide +kernel

theorem secondNear_suffix_slice_048 :
    (((seedHeadRows 57541523968855453 25364273089539473407).drop 323).take 7).all (fullHeadCheck 57541523968855453 25364273089539473407) = true := by
  apply List.all_eq_true.mpr
  intro row hRow
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hRow
  fin_cases i
  · exact seedRow323_checked
  · exact seedRow324_checked
  · exact seedRow325_checked
  · exact seedRow326_checked
  · exact seedRow327_checked
  · exact seedRow328_checked
  · exact seedRow329_checked

end OMA.Erdos1052Z11NearExactTenSeedTraversal
